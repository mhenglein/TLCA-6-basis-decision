"""Literal pass tests and independent reductions of two symbolic equations."""
from collections import Counter
from itertools import product
from runpy import run_path
from subprocess import run

if not __debug__:
    raise RuntimeError("enable assertions")

base = run_path("notes/2026-12-14-single-fourth.py")
trees, ap, program = (base[k] for k in ("trees", "ap", "program"))
K, U, T, Z = "KUTz"


def instantiate(r, x):
    if r == Z:
        return x
    return instantiate(r[0], x), instantiate(r[1], x)


def feed(p, stack, r, mode):
    for _ in range(1500):
        while type(p) is tuple:
            p, y = p
            stack.append(y)
        if p == K and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == U and len(stack) >= 3:
            a, b, x = stack.pop(), stack.pop(), stack.pop()
            stack.append(instantiate(r, x))
            if mode == 0:
                p = ap(b, x, (a, x))
            elif mode == 1:
                p = ap(a, x, (b, x))
            elif mode == 2:
                p = (b, ap(a, x, x))
            else:
                p = (b, (a, x))
        else:
            return p, stack[::-1]
    return "UNKNOWN", []


def solo():
    # A single distinguished input and old active operands on both sides.
    pools = [[K, U, "f"]]
    for i in range(1, 4):
        pools.append([(a, b) for j in range(i) for a in pools[j] for b in pools[i-1-j]])
    fillings = ["f", (K, U), ap(U, K, K)]
    r = Z
    for h in range(1, 5):
        r = r, r
        stats = Counter()
        for ps in pools:
            for p in ps:
                for n in range(5):
                    for e in product(fillings, repeat=n):
                        head, args = feed((p, "X"), list(reversed(e)), r, 3)
                        if head == "X":
                            assert n <= len(args) + 1
                            stats["gain one" if n == len(args) + 1 else "lower"] += 1
                        else:
                            stats["UNKNOWN" if head == "UNKNOWN" else "other"] += 1
        assert stats["gain one"] and stats["lower"]
        print("height", h, stats.total(), sorted(stats.items()))


def normal(r, out):
    # Contract the ground pattern T T, plus K, at any depth.
    if r == Z:
        return T
    x, y = (normal(p, out) for p in r)
    if x == y == T:
        return out
    if type(x) is tuple and x[0] == K:
        return x[1]
    return x, y


def guessed(r, out):
    if r == Z:
        return T
    a, b = (guessed(p, out) for p in r)
    if a == K:
        return K, b
    if type(a) is tuple:
        return a[1]
    if a == b == T:
        return out
    return "?"


def emit(r):
    if r == Z:
        return "dot"
    return f"(.fork {emit(r[0])} {emit(r[1])})"


def returns():
    samples, lean, expected = [], [], []
    for n in range(1, 10):
        rows = Counter()
        for r in trees(Z*n):
            mask = ""
            for v in [(K, T), K]:
                k = guessed(r, v) == v
                assert k == (normal(r, v) == v)
                mask += str(int(k))
            rows[mask] += 1
            if mask[0] == "1" and n <= 7 and n != 2:
                samples.append((r, mask))
            if n <= 7:
                lean.append(emit(r))
                expected.append(mask)
        print("leaves", n, sorted(rows.items()))
    # One Lean execution to compare all trees up to seven leaves.
    src = ("import FrontierResearch.SingleOrbitCheck\n"
           "open FrontierResearch SingleOrbitCheck SingleShape\n"
           "def samples : List Block := [" + ",".join(lean) + "]\n"
           "#eval samples.forM fun r => IO.println ((if compute (.wrap .seed) r = .wrap .seed "
           "then \"1\" else \"0\") ++ (if compute .k r = .k then \"1\" else \"0\"))\n")
    v = run(["lake", "env", "lean", "--stdin"], cwd="formal", text=True, input=src,
            capture_output=True, check=True)
    assert expected == v.stdout.splitlines(), v.stdout[:200]
    print("Lean comparisons", len(expected))
    for r, mask in samples:
        d, v = 0, r
        while v != Z:
            d += 1
            v = v[0]
        for i in range(3 if mask[1] == "1" else 1):
            _, s, l = program(i, d)
            # H t is used literally. Check that self-application returns the correct
            # payload by letting it use a dummy and comparing the subsequent decoder.
            assert feed(ap(l, s, instantiate(r, "F"), "X", "Y"), ["!"], r, i) == ("F", ["!"])
            assert feed(ap(l, ap(s, s, "u"), instantiate(r, "F"), "X", "Y"), ["!"], r, i) == ("F", ["!"])
    print("uneven decoder pairs", sum(3 if m[1] == "1" else 1 for _, m in samples))


if __name__ == "__main__":
    solo()
    returns()
