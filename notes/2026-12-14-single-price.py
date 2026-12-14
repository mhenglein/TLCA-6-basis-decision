"""Two terminal copies. Compare path costs and try literal single-use inputs."""
from collections import Counter
from itertools import product
from runpy import run_path
from subprocess import run

if not __debug__:
    raise RuntimeError("enable assertions")

four = run_path("notes/2026-12-14-single-fourth.py")
trees, ap, clock = (four[k] for k in ("trees", "ap", "clock"))
K, U, Z = "KUz"
S = Z, Z
CORE = "b", ("a", Z)


def costs(t, h, sent=(), total=0, stop=None):
    if t == stop or type(t) is str:
        if t == stop or t == h:
            yield total
        return
    x, y = t
    yield from costs(x, h, sent, total-1, stop)
    yield from costs(y, h, sent+(x,), total+int(t not in sent), stop)


def fit(t, letter, allowance, stop=None):
    return all(i <= allowance for i in costs(t, letter, stop=stop))


def test(w, d):
    v = w, S
    t = ap(d, v, v)
    return (fit(t, "a", -2) and fit(t, "b", -2) and fit(w, Z, 1)
            and (fit(d, Z, 1, v) or (d == CORE and w == Z)))


def samples(w):
    # Positive and negative controls for the price test itself.
    v = w, S
    for a, b in [("a", "b"), ("b", "a")]:
        for outer, inner in product([[], [Z], [S]], repeat=2):
            p = ap(a, *outer, ap(b, *inner, Z))
            for tail in [[], [v], [v, v], [S], [(Z, S)]]:
                yield ap(p, *tail)
    yield ap((Z, "a"), (Z, "b"))
    yield "a", (Z, ("b", Z))
    yield Z, (Z, ("a", "b"))


def emit(t):
    if type(t) is str:
        return {"SLOT": "SLOT", "a": "kr", "b": "gr", Z: "hole"}[t]
    return f"(.fork {emit(t[0])} {emit(t[1])})"


def block(w):
    if w == Z:
        return "dot"
    return f"(.fork {block(w[0])} {block(w[1])})"


def compare():
    blocks = [w for i in range(1, 7) for w in trees(Z*i)]
    status, expected = Counter(), []
    for w in blocks:
        row = ""
        for d in samples(w):
            v = w, S
            p = ap(d, v, v)
            k, l = test(w, d), clock(p)
            status[k, l] += 1
            row += str(int(k)) + str(int(l))
        expected.append(row)
    print("blocks", len(blocks), "fine", sum(fit(w, Z, 1) for w in blocks))
    print("visits", status.total(), "(cycle, C079)", sorted(status.items()))
    print("right triple at 2..9", [(n, test(Z, ap(CORE, *[(Z, S)]*(n-2)))) for n in range(2, 10)])
    assert status[True, False]
    # Replace the block only in the marked samples.
    source = """
import FrontierResearch.SingleCycleLists
open FrontierResearch SingleShape SingleCycleBase SingleCycleBody TriadRows
def casesFor (v : Row) : List Row := [SAMPLES]
def bits (w : Block) := String.ofList ((casesFor (target w)).flatMap fun d =>
  [if SingleCycleTest.test w d then '1' else '0',
   if SingleTimeTest.test (body d w) then '1' else '0'])
#eval show IO Unit from do
  for w in ([BLOCKS] : List Block) do
    IO.println (bits w)
""".replace("SAMPLES", ",".join(emit(d).replace("(.fork SLOT (.fork hole hole))", "v")
                               for d in samples("SLOT"))).replace("BLOCKS", ",".join(map(block, blocks)))
    reply = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
                text=True, capture_output=True)
    if reply.returncode:
        raise AssertionError(reply.stdout[:1200])
    assert reply.stdout.splitlines() == expected
    print("path comparison PASS")


def raw(p, e, w, repeat):
    def instantiate(t, x):
        if t == Z:
            return x
        return instantiate(t[0], x), instantiate(t[1], x)

    stack = list(reversed(e))
    t = p, "X"
    for _ in range(400):
        while type(t) is tuple:
            t, arg = t
            stack.append(arg)
        if t == K and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
        elif t == U and len(stack) >= 3:
            a, b, z = stack.pop(), stack.pop(), stack.pop()
            stack.extend([(instantiate(w, z), (z, z))]*repeat)
            t = b, (a, z)
        else:
            if t == "X":
                gain = len(e) - len(stack)
                assert gain <= 1
                return "one" if gain == 1 else "lower"
            return "other"
    return "UNKNOWN"


def controls():
    pools = [[K, U, "f"]]
    for i in range(1, 4):
        pools.append([(a, b) for j in range(i) for a in pools[j] for b in pools[i-1-j]])
    for w, repeat in [(Z, 2), (Z, 3), (S, 3), ((S, Z), 4)]:
        assert test(w, ap(CORE, *[(w, S)]*(repeat-2)))
        stats = Counter(raw(p, e, w, repeat)
                        for size in pools for p in size for n in range(5)
                        for e in product(["f", (K, U), ap(U, K, K)], repeat=n))
        assert stats["one"] and stats["lower"]
        print("block", w, "trailing", repeat, sorted(stats.items()))


if __name__ == "__main__":
    compare()
    controls()
