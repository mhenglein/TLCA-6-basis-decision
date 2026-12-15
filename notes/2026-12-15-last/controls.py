"""Separate constructor and literal whole-head evaluator for the last slot.

Only K and U can fire. A term is a pair or a string. Sharing is local to
one substitution, and the output checks compare complete normal forms.
"""
from collections import Counter
from dataclasses import dataclass


def ap(f, *args):
    for a in args:
        f = (f, a)
    return f


def power(f, n, x):
    for _ in range(n):
        x = (f, x)
    return x


def tag(k, i):
    return power(k, i, k)


def readout(k, g, a, c):
    return ap(g, (g, (k, a)), (g, (k, c)))


def pair(k, g, a, b):
    return readout(k, g, power(k, 4, a), power(k, 3, b))


def second(k, x):
    return (x, tag(k, 2))


def marker(k, g, d, q, y, selector=19):
    data = pair(k, g, d, pair(k, g, g, q))
    table = readout(k, g, tag(k, selector), power(k, 7, data))
    return ap(g, table, (g, y))


def pick(s, a, b):
    return ap(s, (s, a), b, s)


def atom(k, g, i):
    return pair(k, g, tag(k, i), k)


def node(k, g, a, b):
    return pair(k, g, tag(k, 2), pair(k, g, a, b))


def pack(k, g, items, end):
    for x in reversed(items):
        end = pair(k, g, k, pair(k, g, x, end))
    return end


def invoke(k, g, t, s):
    record = marker(k, g, (k, k), pair(k, g, t, s), k)
    return ap(g, k, (k, k), record)


def execute(k, g, q):
    t, s = (q, k), second(k, q)
    head, data = (t, k), second(k, t)
    cells = [s]
    for _ in range(3):
        cells.append(second(k, second(k, cells[-1])))
    a, b, x = [(second(k, c), k) for c in cells[:3]]
    no = (k, k)

    def guard(n, y):
        for c in reversed(cells[:n]):
            y = pick((c, k), y, no)
        return y

    split = pack(k, g, [x, node(k, g, b, x)], cells[3])
    branches = [
        guard(2, invoke(k, g, a, cells[2])),
        guard(3, invoke(k, g, a, split)),
        invoke(k, g, (data, k), pack(k, g, [second(k, data)], s)),
        pick((s, k), no, k),
        no,
    ]
    args = [power(ap(head, *([head] * i)), 4-i, y) for i, y in enumerate(branches)]
    return ap(head, *args, head)


def translate(k, g, m):
    if isinstance(m, str):
        return atom(k, g, {"K": 0, "S": 1, "yes": 3, "no": 4}[m])
    return node(k, g, translate(k, g, m[0]), translate(k, g, m[1]))


def test(k, g, m, stack=("no", "yes")):
    items = [translate(k, g, t) for t in stack]
    return invoke(k, g, translate(k, g, m), pack(k, g, items, pair(k, g, (k, k), k)))


def decoders(z):
    k = (z, z)
    g = (second(k, second(k, z)), k)
    return k, g


def construct(m, h):
    a, b, z = "t", "b", "x"
    k, g = decoders(z)
    d = second(k, z)
    q = second(k, second(k, d))
    j = pick((d, k), k, (k, execute(k, g, q)))
    y = z
    for _ in range(5):
        v = power(k, 6, y)
        probe = ap(g, v, tag(k, 3), k)
        y = power(probe, 2, ap(g, v, k, k))
    payload = power(test(k, g, m), 5, power(k, h, y))
    rest = ap(j, payload, *([k] * (h+32)))
    return ap(b, (a, z), rest, (z, z))


def count(body):
    # Reuse the count of shared subtrees while counting all occurrences.
    memo = {}
    pending = [(body, False)]
    while pending:
        t, seen = pending.pop()
        if id(t) in memo:
            continue
        if isinstance(t, str):
            memo[id(t)] = Counter([t])
        elif seen:
            memo[id(t)] = memo[id(t[0])] + memo[id(t[1])]
        else:
            pending.extend([(t, True), (t[0], False), (t[1], False)])
    return memo[id(body)]


@dataclass(eq=False, slots=True)
class Closure:
    tree: object
    env: object = None
    head: object = None


class Frame:
    """Share identical subexpressions only within the same substitution."""
    def __init__(self, values):
        self.values = values
        self.cache = {}

    def node(self, tree):
        if isinstance(tree, str) and tree in ("t", "b", "x"):
            return self.values[{"t": 0, "b": 1, "x": 2}[tree]]
        key = id(tree)
        if key not in self.cache:
            self.cache[key] = Closure(tree, self)
        return self.cache[key]


class Evaluator:
    def __init__(self, body, limit=2_000_000):
        self.body = body
        self.limit = limit
        self.calls = 0
        self.checks = 0

    def expose(self, p):
        # Lazy head reduction. Frames (argument, original closure) apply
        # the pending operand to a weak head. A None frame caches a result.
        frames = []
        while True:
            if p.head is None:
                tree = p.tree
                if isinstance(tree, tuple):
                    frames.append((p.env.node(tree[1]), p))
                    p = p.env.node(tree[0])
                    continue
                p.head = (tree, ())
            if not frames:
                return p.head
            arg, outer = frames.pop()
            if arg is None:
                outer.head = p.head
                p = outer
                continue
            h, args = p.head
            args = (*args, arg)
            if (h == "K" and len(args) == 2) or (h == "U" and len(args) == 3):
                self.calls += 1
                if self.calls > self.limit:
                    raise RuntimeError("UNKNOWN: reduction limit")
                frames.append((None, outer))
                p = args[0] if h == "K" else Frame(args).node(self.body)
            else:
                outer.head = (h, args)
                p = outer

    def check(self, subject, expected, label):
        stack = [(Frame(()).node(subject), expected)]
        while stack:
            p, target = stack.pop()
            h, args = self.expose(p)
            expected_args = []
            while isinstance(target, tuple):
                expected_args.append(target[1])
                target = target[0]
            if h != target or len(args) != len(expected_args):
                raise AssertionError((label, (h, len(args)), (target, len(expected_args))))
            stack.extend(zip(args, reversed(expected_args)))
        self.checks += 1


K, U = "K", "U"
I = ap("S", K, K)
zero = (K, I)
one = ap("S", ap("S", (K, "S"), K), zero)


def projection():
    data = pair(K, U, K, pair(K, U, U, K))
    read = readout(K, U, tag(K, 19), power(K, 7, data))
    runner = ap(U, K, (K, K))

    def stages(a, b):
        return ap(U, a, ap(U, b, runner))

    p = stages(U, (U, read))
    for _ in range(9):
        p = stages(K, p)
    return ap(U, p, (U, (K, tag(K, 6))))


def controls(m, halt):
    body = construct(m, 128)
    tally = count(body)
    if set(tally) != set("tbx") or tally["t"] != 1 or tally["b"] != 1 or tally["x"] <= 1:
        raise ValueError(tally)
    ev = Evaluator(body, limit=500_000)
    check = ev.check
    check(ap(U, K, K, "A"), "A", "common identity")
    check(ap(pair(K, U, "A", "B"), K), "A", "first field")
    check(second(K, pair(K, U, "A", "B")), "B", "second field")
    for d in (K, (K, K)):
        z = marker(K, U, d, "Q", "Y")
        k, g = decoders(z)
        check(k, K, "key")
        check(g, U, "engine")
        record = second(K, z)
        check((record, K), d, "mode")
        check(second(K, second(K, record)), "Q", "configuration")
    wrong = marker(K, U, K, K, "Y", 21)
    check((wrong, wrong), tag(K, 2), "old 21-field count fails")
    check(test(K, U, "K", []), (K, K), "short K")
    check(test(K, U, "K", ["yes"]), (K, K), "short K, one operand")
    for n in range(3):
        check(test(K, U, "S", ["yes"] * n), (K, K), f"short S, {n} operands")
    check(test(K, U, "yes", ["no"]), (K, K), "surplus on the accept marker")
    check(test(K, U, "no", []), (K, K), "bare reject")
    check(test(K, U, "yes", []), K, "bare accept")
    check(test(K, U, m), K if halt else (K, K), "program")
    if halt:
        y = marker(K, U, K, K, "Y")
        k, g = decoders(y)
        check(test(k, g, m), K, "same input")
        f = projection()
        check(ap(f, "A", "B", "C", "D"), "A", "closed projection with distinct operands")
        check(ap(f, "A", "B", "C", "D", "Z"), ("A", "Z"), "surplus retained")
    print(f"{'zero' if halt else 'one'}: (t,b,x)=(1,1,{tally['x']}), {ev.checks} checks, "
          f"{ev.calls} cached-evaluator contractions")


if __name__ == "__main__":
    controls(zero, True)
    controls(one, False)
    print("PASS: literal controls only. No inference from search exhaustion.")
