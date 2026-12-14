"""Finite controls for the selected-head clock and fourth-copy reduction.

Run from the repository root with Python 3.12 after building SingleFourth
and SingleTimeLists. Counts are external to Lean.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")

K, U, X, Z, END = "KUXz!"
NODE_CAP = 350000
STEP_CAP = 1 << 128
SQ = (Z, Z)


def ap(t, *args):
    for x in args:
        t = (t, x)
    return t


def pad(d, x=K):
    for _ in range(d):
        x = K, x
    return x


def shape(mode, a, b, z, height=1):
    r = z
    for _ in range(height):
        r = r, r
    if mode == 0:
        return ap(b, z, (a, z), r)
    if mode == 1:
        return ap(a, z, (b, z), r)
    assert mode == 2
    return ap(b, ap(a, z, z), r)


def program(mode, height=1):
    def w(a, b):
        return (ap(U, a, (K, b)), ap(U, (K, b), a), ap(U, (K, a), b))[mode]

    def a(x):
        return ap(U, (K, x), (U, K))

    def b(x):
        return ap(U, (U, pad(1)), (K, x))

    if mode == 0:
        h, l = (U, K), a(pad(5))
        stages = [K]*9 + [U, K, (U, a(pad(15)))]
    elif mode == 1:
        h, l = w((U, (K, ap(U, K, K))), U), b(pad(4))
        stages = [K]*9 + [(U, ap(U, b(pad(11)), pad(5)))]
    else:
        c = w((U, pad(10)), w((U, pad(6 + height)), (U, pad(5 + height))))
        h, l = ap(U, K, U), (U, pad(7))
        stages = [K]*6 + [U, (U, (K, c))]
    t = "F"
    for f in stages:
        t = f, t
    p = h
    for f in reversed(stages):
        p = w(f, w(p, w(K, pad(1))))
    return w(p, l), (h, t), l


def ticks(mode, t, n, goal):
    stack = []
    calls = 0
    for _ in range(n):
        if type(t) is tuple:
            t, x = t
            stack.append(x)
        elif t == K and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
            calls += 1
        elif t == U and len(stack) >= 3:
            t = shape(mode, stack.pop(), stack.pop(), stack.pop())
            calls += 1
        else:
            raise AssertionError("early stop")
    assert ap(t, *reversed(stack)) == goal
    return calls


def size(t):
    if type(t) is tuple:
        return size(t[0]) + size(t[1])
    assert t in (K, U)
    return 1


def observe(mode, p, height):
    d = 2
    nodes, ids, memo = [], {}, {}

    def atom(v):
        if v not in ids:
            if len(nodes) >= NODE_CAP:
                raise TimeoutError("nodes")
            ids[v] = len(nodes)
            nodes.append(v)
        return ids[v]

    def encode(v):
        if type(v) is tuple:
            return atom((encode(v[0]), encode(v[1])))
        return atom(v)

    def join(v):
        return atom((join(v[0]), join(v[1]))) if type(v) is tuple else v

    def reduce(t):
        if t in memo:
            return memo[t]
        v = nodes[t]
        if type(v) is tuple:
            h, st, cost = reduce(v[0])
            st = st + (v[1],)
            if h == atom(K) and len(st) == 2:
                h, st, m = reduce(st[0])
                cost += m + 1
            elif h == atom(U) and len(st) == 3:
                a, b, z = st
                h, st, m = reduce(join(shape(mode, a, b, z, height)))
                cost += m + 1
        else:
            h, st, cost = t, (), 0
        if cost >= STEP_CAP:
            raise TimeoutError("steps")
        memo[t] = h, st, cost
        return memo[t]

    def check(args, rest):
        y, s, c = reduce(encode(ap(p, X, *args, *rest)))
        assert y == atom(X) and s == tuple(atom(i) for i in rest)
        return c

    steps = check(["F"]*d, [])
    assert check(range(d), [END]) == steps
    memo.clear()
    ids.clear()
    return steps, len(nodes)


@cache
def trees(xs):
    if len(xs) == 1:
        return (xs[0],)
    return tuple((a, b) for j in range(1, len(xs))
                 for a in trees(xs[:j]) for b in trees(xs[j:]))


def split(t):
    args = []
    while type(t) is tuple:
        t, z = t
        args.append(z)
    return t, args[::-1]


def classify(t):
    a, args = split(t)
    if a == Z:
        return "negative shape"
    i = next(j for j, s in enumerate(args) if "a" in str(s) or "b" in str(s))
    b, inside = split(args[i])
    outer, tail = args[:i], args[i+1:]
    if b == Z or not (outer or tail) or not inside or inside[-1] != Z:
        return "negative shape"
    if not tail:
        return "positive retract"
    if not outer and a == "a":
        return "negative unpadded"
    if all(x == Z for x in outer+inside+tail):
        return "negative dots"
    for j in range(3):
        if t == shape(j, "a", "b", Z):
            return "positive staged"
    p = (outer, inside[:-1], tail)
    if p == ([], [], [(SQ, Z)]):
        return "positive left"
    if p == ([], [], [(Z, SQ)]):
        return "open right"
    if p == ([], [], [Z, SQ]):
        return "negative clock"
    assert p in [([SQ], [], [Z]), ([], [SQ], [Z]), ([], [], [SQ, Z])]
    return "negative weight"


def paths(t, sent=frozenset(), history=()):
    if type(t) is str:
        yield t, history
        return
    a, b = t
    cost = int(a != b and t not in sent)
    yield from paths(a, sent, history+((-1, t),))
    yield from paths(b, sent | {a}, history+((cost, t),))


def pairs(t):
    return t == SQ or (type(t) is tuple and all(map(pairs, t)))


def clock(t):
    tied = set()
    paths_z = []
    for slot, trace in paths(t):
        g = sum(k for k, _ in trace)
        if g > {"a": -2, "b": -1, Z: 1}[slot]:
            return False
        if slot == Z:
            paths_z.append(trace)
            if g == 1:
                tied.update(trace[:i] for i in range(len(trace)))
    # At every prefix still admitting equality, the right edge must
    # meet its whole budget. A cheaper maximum at this prefix would
    # already have discharged the tight test by its loose alternative.
    for trace in paths_z:
        g = 0
        for i, (k, node) in enumerate(trace):
            if trace[:i] not in tied:
                break
            g += k
            if k == 0:
                if sum(n for n, _ in trace) == 1:
                    return False
                break
            if g == 1:
                if not pairs(node[1]):
                    return False
                if sum(n for n, _ in trace) == 1 and not any(
                        e >= 0 and parent[0] == Z for e, parent in trace[i+1:]):
                    return False
                break
    return True


def compare():
    words = sorted(set(permutations("abzzzz")))
    bodies = [t for word in words for t in trees(word)]
    assert len(bodies) == len(set(bodies)) == 1260
    verdict = Counter(map(classify, bodies))
    print("census", sorted(verdict.items()))
    counts = Counter(classify(t).split()[0] for t in bodies)
    assert counts == {"positive": 22, "negative": 1237, "open": 1}
    flags = [clock(t) for t in bodies]
    assert all(classify(t).startswith("negative") for t, hit in zip(bodies, flags) if hit)

    # Check all shapes directly using the same ordering of leaf words.
    row = {"a": "kr", "b": "gr", Z: "hole"}
    ws = ",".join("[" + ",".join(map(row.get, w)) + "]" for w in words)
    source = """
import FrontierResearch.SingleTimeLists
open FrontierResearch TriadRows SingleTimeTest SingleShadowSquare SingleShape
def build : Nat → List Row → List Row
  | 0,_ => []
  | m+1,xs => if xs.length = 1 then xs else
    (List.range (xs.length-1)).flatMap fun i =>
      (build m (xs.take (i+1))).flatMap fun x =>
        (build m (xs.drop (i+1))).map fun y => Body.fork x y
def ws : List (List Row) := [WORDS]
def line (l : List Row) := String.ofList (l.map fun t => if test t then '1' else '0')
#eval show IO Unit from do
  IO.println (line (ws.flatMap (build 6)))
  let family := (List.range 4).map square
  let someBlocks := [] :: (family.map fun x => [x])
  for flip in [false,true] do
    let rows := someBlocks.flatMap fun p => someBlocks.flatMap fun q =>
      family.flatMap fun r => family.map fun h =>
        nest flip p (q++[dot]) [r,h]
    IO.println (line rows)
""".replace("WORDS", ws)
    r = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
            text=True, capture_output=True)
    if r.returncode:
        raise RuntimeError(r.stderr + r.stdout[-800:])
    lines = iter(r.stdout.splitlines())
    assert next(lines) == "".join("01"[f] for f in flags)
    print("clock exclusions among 1260", sum(flags))

    family = [Z]
    for _ in range(3):
        family.append((family[-1], family[-1]))
    blocks = [()] + [(x,) for x in family]
    for a, b in ["ab", "ba"]:
        flags = []
        for p, q, r, s in product(blocks, blocks, family, family):
            flags.append(clock(ap(a, *p, ap(b, *q, Z), r, s)))
            assert s == Z or flags[-1]
        assert next(lines) == "".join("01"[f] for f in flags)
        print("clock", a+b, len(flags), sum(flags))
    assert next(lines, None) is None


if __name__ == "__main__":
    compare()
    print("program leaves h1-self-calls h1-decode-calls terminal-height full-calls nodes")
    for i, (j, k) in enumerate([(98, 79), (232, 106), (407, 222)]):
        p, s, l = program(i)
        calls = ticks(i, (s, s), j, (K, s)), ticks(i, ap(l, s, ("F", "F"), X, X), k, "F")
        for h in (1, 3, 5):
            p = program(i, h)[0]
            try:
                print(i, size(p), *calls, h, *observe(i, p, h))
            except (TimeoutError, RecursionError) as error:
                print(i, h, "UNKNOWN", str(error))
