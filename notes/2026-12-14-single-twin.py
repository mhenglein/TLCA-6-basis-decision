"""External controls for the leading-list bound and a failure with a first leaf."""
from collections import Counter
from itertools import product
from runpy import run_path
from subprocess import run

if not __debug__:
    raise RuntimeError("enable assertions")

four = run_path("notes/2026-12-14-single-fourth.py")
trees, ap, clock = (four[k] for k in ("trees", "ap", "clock"))
K, U, Z = "KUz"


def perfect(h):
    t = Z
    for _ in range(h):
        t = t, t
    return t


def price(t):
    if t == Z:
        return 0
    # A perfect tree has just one leaf depth.
    if len(set(depths(t))) == 1:
        return 1
    return max(price(t[0])-1, price(t[1])+1)


def depths(t, d=0):
    if t == Z:
        yield d
        return
    for u in t:
        yield from depths(u, d+1)


def first(t):
    return t != Z


def emit(t):
    return "dot" if t == Z else f"(.fork {emit(t[0])} {emit(t[1])})"


def compare():
    forms = [t for i in range(1, 7) for t in trees(Z*i)] + [perfect(3), perfect(4)]
    assert len(forms) == len(set(forms))
    source = """
import FrontierResearch.SingleTwinProof
open FrontierResearch SingleShape SingleShadowRho
def forms : List Block := [SAMPLES]
#eval IO.println (forms.map rho)
#eval IO.println (forms.map SingleTwinProof.begins)
#eval show IO Unit from do
  for p in forms do
    IO.println (String.ofList (forms.map fun q =>
      if SingleTwinProof.test [p,q] then '1' else '0'))
""".replace("SAMPLES", ",".join(map(emit, forms)))
    r = run(["lake", "env", "lean", "--stdin"], cwd="formal", text=True, input=source,
            capture_output=True)
    if r.returncode:
        raise AssertionError(r.stdout[:1200])
    bits = r.stdout.splitlines()
    assert bits[0] == str(list(map(price, forms)))
    assert bits[1] == str(list(map(first, forms))).lower()
    status = Counter()
    for p, line in zip(forms, bits[2:], strict=True):
        for q, bit in zip(forms, line, strict=True):
            t = ap("b", p, q, ("a", Z), Z)
            res = first(p) and price(p) <= 2 and price(q) <= 1
            assert res == (bit == "1")
            status[res, clock(t)] += 1
    print("pairs", status.total(), "(leading, C079)", sorted(status.items()))


def run_one(p, e, ps):
    def put(t, x):
        if t == Z:
            return x
        return put(t[0], x), put(t[1], x)

    stack = list(reversed(e))
    t = p, "X"
    for _ in range(500):
        while type(t) is tuple:
            t, v = t
            stack.append(v)
        if t == K and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
        elif t == U and len(stack) >= 3:
            a, t, x = stack.pop(), stack.pop(), stack.pop()
            stack.extend((x, (a, x)))
            stack.extend(put(s, x) for s in reversed(ps))
        else:
            if t == "X":
                assert len(e) <= len(stack)+1
                return "one" if len(e) == len(stack)+1 else "lower"
            return "other"
    return "UNKNOWN"


def controls():
    pools = [[K, U, "f"]]
    for i in range(1, 4):
        pools.append([(a, b) for j in range(i) for a in pools[j] for b in pools[i-1-j]])
    z = Z
    sq = z, z
    for ps in [[perfect(3)], [sq, perfect(4)], [(sq, (z, sq)), z, sq], [(z, sq), z]]:
        assert first(ps[0]) and all(price(p) <= len(ps)-i for i, p in enumerate(ps))
        stats = Counter(run_one(p, e, ps)
                        for size in pools for p in size for n in range(5)
                        for e in product(["f", (K, U), ap(U, K, K)], repeat=n))
        assert stats["one"] and stats["lower"]
        print("leading length", len(ps), sorted(stats.items()))


def high(h):
    # Ordinary grouped head calls. A tag names the only supplied q.
    # Never memoize a head call. Identical subterms share an identifier.
    nodes, index = [], {}

    def intern(x):
        if x not in index:
            if len(nodes) >= 100000:
                raise TimeoutError("nodes")
            index[x] = len(nodes)
            nodes.append(x)
        return index[x]

    k, u, payload, tag = map(intern, "KUX@")

    def join(x, *args):
        for y in args:
            x = intern((x, y))
        return x

    def pad(i, v=k):
        assert i >= 0
        for _ in range(i):
            v = join(k, v)
        return v

    p, H = join(u, k, pad(1)), join(u, k, pad(2, u))
    j, s = 2*h+3, 3*(h+1)
    width = 3*j+5
    slots = {0: pad(width+s-1), 3: pad(width-5+3*h), 3*j: pad(width-3*j-2, payload)}
    for i in range(h):
        loc = s-3*i
        slots[loc] = pad(width-loc-2+3*i-1, H)
    for i in range(1, h+1):
        loc = s+3*i
        slots[loc] = pad(width-loc-2+3*i-2)
    assert len(slots) == 2*h+3
    c = k
    for i in range(j+1):
        c = join(u, pad(1, slots.get(3*i, k)), c)
    q, end = join(u, k, c), pad(3*j)
    stack = [end] + [pad(s+3*i) for i in range(1, h)]
    term = join(p, tag)
    step, seen = 0, None
    while step < 2000000:
        while type(nodes[term]) is tuple:
            term, y = nodes[term]
            stack.append(y)
        if term == tag:
            if stack == [end]:
                assert seen is None
                seen = step
            term = q
            continue
        if term == k and len(stack) >= 2:
            term = stack.pop()
            stack.pop()
        elif term == u and len(stack) >= 3:
            a, term, z = stack.pop(), stack.pop(), stack.pop()
            f = z
            for _ in range(h):
                f = join(f, f)
            stack.extend([z, join(a, z), f, z])
        else:
            assert term == payload and not stack and seen is not None
            return h, h-1, seen, step
        step += 1
    raise TimeoutError("steps")


if __name__ == "__main__":
    compare()
    controls()
    print("leaf first (height, active gain, calls to tag, calls to bare X)")
    for height in range(1, 9):
        print(high(height))
