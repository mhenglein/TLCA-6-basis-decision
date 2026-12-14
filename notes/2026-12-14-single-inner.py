"""Independent path and head checks for SingleInnerDecision.

Run after building that module. Only grouped K,U contractions are used
to test projection programs. Shared head results count at every use.
"""
from functools import cache
from itertools import product
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")

K, U, X, Z, END = "KUXz!"
NODE_CAP = 350000
STEP_CAP = 1 << 60


def ap(p, *args):
    for a in args:
        p = (p, a)
    return p


def pad(n, p):
    assert n >= 0
    for _ in range(n):
        p = (K, p)
    return p


def leaves(p):
    if type(p) is tuple:
        return leaves(p[0]) + leaves(p[1])
    assert p in (K, U, Z)
    return 1


def cas(n, left=(Z, Z)):
    q = Z
    for _ in range(n):
        q = left, q
    return q


def comb(n):
    return cas(n, Z)


@cache
def trees(n):
    if n == 1:
        return [Z]
    return [(a, b) for i in range(1, n) for a in trees(i) for b in trees(n - i)]


@cache
def lists(n):
    if n == 0:
        return [()]
    return [(a,) + b for i in range(1, n + 1) for a in trees(i) for b in lists(n - i)]


def weight(s):
    n = 0
    while type(s) is tuple:
        n += 1
        s, first = s
    return 2 + n + (weight(first) if n else 0)


def factors(s):
    h = 0
    m = set()
    while s != Z:
        a, s = s
        if a == Z:
            return 0
        m.add(weight(a))
        h += 1
    return h if len(m) == 1 else 0


def rank(s):
    if s == Z:
        return 0
    n = rank(s[0])
    return n - 1 if n else rank(s[1]) + 1


def offsets(s, i=0):
    if s == Z:
        yield i
    else:
        yield from offsets(s[0], i - 1)
        yield from offsets(s[1], i + 1)


def bounds(qs):
    upper = lower = False
    for i, q in enumerate(reversed(qs)):
        target = i + 2
        upper |= any(d >= target for d in offsets(q))
        lower |= max(rank(q), factors(q)) >= target
    assert not lower or upper
    return "Y" if lower else "?" if upper else "N"


def compare():
    src = """
import FrontierResearch.SingleInnerDecision
open FrontierResearch SingleShape SingleInnerDecision
def groups : Nat → List (List Block × List (List Block))
  | 0 => [([], [[]])]
  | n+1 =>
    let t := groups n
    let earlier := t.drop 1
    let a : List Block := if n=0 then [dot] else (earlier.zip earlier.reverse).flatMap fun p =>
      p.1.1.flatMap fun x => p.2.1.map fun y => Body.fork x y
    let newer : List (List Block × List (List Block)) := earlier ++ [(a, [])]
    let ls : List (List Block) := (newer.zip t.reverse).flatMap fun p =>
      p.1.1.flatMap fun x => p.2.2.map fun ys => x :: ys
    t ++ [(a, ls)]
def code : Option Bool → Char
  | none => '?'
  | some true => 'Y'
  | some false => 'N'
#eval show IO Unit from do
  for (_,ss) in groups 9 do
    IO.println (String.ofList (ss.map fun s => code (test s)))
  let family := (List.range 6).flatMap fun i => [SingleCascade.cascade i,right i]
  let mut ss : List (List Block) := [[]]
  for _ in List.range 4 do
    ss := family.flatMap fun a => ss.map fun s => a::s
    IO.println (String.ofList (ss.map fun s => code (test s)))
"""
    r = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=src,
            capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stderr + r.stdout[:1000])
    lines = iter(r.stdout.splitlines())
    print("leaves lists positive negative undecided")
    for n in range(10):
        values = next(lines)
        assert values == "".join(map(bounds, lists(n)))
        print(n, len(values), *(values.count(x) for x in "YN?"))
    print("length coded-lists positive negative undecided")
    for n in range(1, 5):
        values = next(lines)
        # Enumerate choices by height directly. Two constructors at each height.
        expect = "".join("Y" if any(h >= n - i + 1 for i, h in enumerate(seq))
                         else "N" for seq in product([j // 2 for j in range(12)], repeat=n))
        assert values == expect
        print(n, len(values), *(values.count(x) for x in "YN?"))
    assert next(lines, None) is None


def build(qs, pos, use_rank, size=None):
    n = len(qs)
    q = qs[pos]

    def w(a):
        return U, pad(n, a)

    def W(a, b):
        return w(a), b

    def send(j, p):
        for _ in range(j):
            p = W(K, p)
        return p

    if use_rank:
        H = rank(q)
        m = leaves(q) + 2 if size is None else size
        assert m >= 2
        k = 2 * m + 1
        put = [w((K, pad(2*k-i-2, K))) for i in range(m)]
        c = W(put[-2], put[-1])
        for a in reversed(put[:-2]):
            c = W(a, c)
    else:
        H = factors(q)
        k = 3
        c = w((K, pad(weight(q[0]), K)))
    d = H - (n - pos - 1)
    assert d >= 2
    g = ap(U, pad(pos, K), K)
    j = d - 2
    p = send(j, W(U, W(w(c), g)))
    while j < n + 4:
        p = send(d - 1, W(p, g))
        j += d - 1
    return W(p, w(pad(k - 1, K))), j - n - 2, k


def observe(qs, p, d):
    nodes, ids, memo = [], {}, {}

    def atom(v):
        if v not in ids:
            if len(nodes) >= NODE_CAP:
                raise TimeoutError("nodes")
            ids[v] = len(nodes)
            nodes.append(v)
        return ids[v]

    def encode(v, z=None):
        if type(v) is tuple:
            return atom((encode(v[0], z), encode(v[1], z)))
        if v == Z:
            assert z is not None
            return z
        return atom(v)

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
                for q in qs:
                    a = atom((a, encode(q, z)))
                h, st, m = reduce(atom((atom((b, atom((a, z)))), z)))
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


def samples():
    for h in range(2, 7):
        yield f"C{h}", [cas(h)], 0, False, None
    for h in [2, 3, 4, 5, 6]:
        yield f"right{h}", [comb(h)], 0, True, None
    yield "right2-small", [comb(2)], 0, True, 2
    for h in [3, 4]:
        yield f"mixed{h}", [(comb(h), (Z, Z))], 0, True, None
    a = ap(Z, comb(2), (Z, Z))
    for n, j, d in [(2, 1, 3), (2, 2, 3), (3, 1, 4), (4, 2, 4), (5, 3, 6), (8, 1, 8)]:
        h = d + n - j
        qs = [a] * n
        qs[j-1] = cas(h)
        yield f"list{n}.{j}.C{h}", qs, j-1, False, None
    yield "different", [(comb(2), (ap(Z, Z, Z, Z, Z), Z))], 0, False, None
    yield "varied", [(ap(Z, Z, Z, Z), (ap(Z, Z, Z, (Z, Z)), Z))], 0, False, None
    yield "right-first", [comb(4), cas(1)], 0, True, None
    yield "right-last", [cas(1), comb(3)], 1, True, None


if __name__ == "__main__":
    compare()
    print("rule depth slots leaves steps nodes")
    for name, qs, pos, strategy, small in samples():
        assert bounds(qs) == "Y"
        p, d, k = build(qs, pos, strategy, small)
        try:
            print(name, d, k, leaves(p), *observe(qs, p, d), flush=True)
        except (TimeoutError, RecursionError) as error:
            print(name, "UNKNOWN", str(error))
