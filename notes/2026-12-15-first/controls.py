"""Independent constructor and head evaluator for the first-slot reduction.

Terms are pairs and strings. The evaluator caches heads of closures and only
knows K and a literal three-parameter tree. No test, decoder or SK shortcuts.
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


def read_left(k, q):
    return ap(q, tag(k, 6))


def read_right(k, q):
    return ap(q, tag(k, 8), k)


def make(k, g, t, a):
    return ap(g, t, power(k, 2, (g, power(k, 2, a))))


def pair(k, g, a, b):
    return make(k, g, make(k, g, k, b), a)


def star(k, g, f, x):
    data = pair(k, g, g, pair(k, g, f, x))
    return ap(g, data, tag(k, 3), k)


def state(k, g, index, data):
    return pair(k, g, tag(k, index), data)


def step(k, q):
    g = read_left(k, q)
    pair_ab = read_right(k, q)
    a, b = read_left(k, pair_ab), read_right(k, pair_ab)
    s, d = read_left(k, a), read_right(k, a)
    branches = [
        state(k, g, 1, b),
        d,
        state(k, g, 3, b),
        state(k, g, 4, pair(k, g, d, b)),
        star(k, g, star(k, g, read_left(k, d), b),
             star(k, g, read_right(k, d), b)),
    ]
    args = [power(ap(s, *([s] * i)), 4-i, y) for i, y in enumerate(branches)]
    return ap(s, *args, s)


def translate(k, g, m):
    if m in ("K", "S"):
        return state(k, g, 0 if m == "K" else 2, k)
    return star(k, g, translate(k, g, m[0]), translate(k, g, m[1]))


def test(k, g, m):
    return star(k, g, translate(k, g, (m, "K")), k)


def pick(s, a, b):
    return ap(s, (s, a), b, s)


def decoders(t):
    k = ap(t, t, t)
    g = ap(t, tag(k, 7), tag(k, 6), *([k] * 7))
    return k, g


def construct(m):
    t, b, x = "t", "b", "x"
    k, g = decoders(t)
    t4 = tag(k, 4)
    s = ap(g, k, t4, k)
    fg = read_left(k, t)
    f0 = pick(s, read_left(k, fg), k)
    f1 = pick(s, read_right(k, fg), k)
    p = pick(s, test(k, g, m), k)
    w = ap(k, x, k)
    v = ap(g, w, t4, tag(k, 18))
    inner = ap(p, v, g)
    first = power(k, 2, (f0, (f1, inner)))
    for _ in range(4):
        first = ap(g, first, t4, k)
    return ap(b, t, t, first, (k, step(k, t)), t, read_left(k, t))


def count(body):
    # By node identity for speed, by occurrence for the resulting counts.
    memo = {}

    def visit(tree):
        if isinstance(tree, str):
            return Counter([tree])
        if id(tree) not in memo:
            memo[id(tree)] = visit(tree[0]) + visit(tree[1])
        return memo[id(tree)]

    return visit(body)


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


def composer(f, g):
    q = pair(K, U, pair(K, U, f, g), power(K, 7, U))
    return ap(U, q, tag(K, 2))


def controls(m, halt):
    body = construct(m)
    tally = count(body)
    assert set(tally) == set("tbx") and tally["b"] == tally["x"] == 1
    assert tally["t"] > 1
    ev = Evaluator(body)
    check = ev.check
    r = make(K, U, K, "b0")
    p = pair(K, U, "a0", "b0")
    q = pair(K, U, pair(K, U, "f", "g"), power(K, 7, U))
    for y, expected in [(K, K), (r, K), (q, U)]:
        k, g = decoders(y)
        check(k, K, "first decoder")
        check(g, expected, "second decoder")
    check(ap(U, "A", tag(K, 4), "D"), "A", "fifth operand")
    check(read_left(K, r), "b0", "single field")
    check(read_left(K, p), "a0", "first field")
    check(read_right(K, p), "b0", "second field")
    check(ap(p, power(K, 8, "X")), ("X", "b0"), "exchange with padding")

    def apply(t, *args):
        for x in args:
            t = star(K, U, t, x)
        return t

    kval, sval = (translate(K, U, s) for s in (K, "S"))
    check(apply(kval, "X", "Y"), "X", "K law")
    # Use K' as both S operands. S K K X must return X.
    check(apply(sval, kval, kval, "X"), "X", "S law")
    check(read_left(K, test(K, U, m)), tag(K, 7 if halt else 1), "zero vs one")
    if halt:
        check(test(K, U, m), K, "test returns literal K")
        check(ap(composer("f", "g"), "X"), ("f", ("g", "X")), "composition")
        swap = pair(K, U, K, "f")
        for _ in range(8):
            swap = composer(swap, K)
        check(ap(swap, "X"), ("X", "f"), "open exchange")
    return tally["t"], ev.checks, ev.calls


if __name__ == "__main__":
    for name, program, halt in [("zero", zero, True), ("one", one, False)]:
        copies, checks, calls = controls(program, halt)
        print(f"{name}: (t,b,x)=({copies},1,1), {checks} checks, {calls} cached-evaluator contractions")
    print("PASS: literal controls only. No inference from search exhaustion.")
