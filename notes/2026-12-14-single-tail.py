"""Conditional controls. P keeps its first input and discards r+1.
There is no P in the problem instance. Nothing here assumes a search
bound or concludes that P is available from the given two primitives.
"""
from collections import Counter
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("2026-12-14-single-check.py")))
bodies, pad, put, spine, subst = (lib[k] for k in ("bodies", "pad", "put", "spine", "subst"))
abstract = run_path(str(Path(__file__).with_name("2026-12-14-single-project.py")))["abstract"]


def evaluate(term, body, r):
    """Contract the literal body and consume all of P's operands at once."""
    steps = 0

    def normal(t):
        nonlocal steps
        while True:
            h, xs = spine(t)
            if h == "P" and len(xs) >= r+2:
                t = put(xs[0], *xs[r+2:])
            elif h == "K" and len(xs) >= 2:
                t = put(xs[0], *xs[2:])
            elif h == "U" and len(xs) >= 3:
                t = put(subst(body, dict(zip("tbx", xs))), *xs[3:])
            else:
                return put(h, *(normal(x) for x in xs))
            steps += 1
            assert steps < 1_000_000

    return normal(term), steps


def test(body, outer, ps, qs, rs):
    m, n, r = len(ps), len(qs), len(rs)
    assert r > 0 and (m or outer == "b")

    def W(a, b):
        first, second = pad(a, n), pad(b, m)
        return put("U", first, second) if outer == "b" else put("U", second, first)

    def E(i):
        if i == 0:
            return identity
        e = "K"
        for _ in range(i-1):
            e = W("P", e)
        return e

    def H(a, b):
        return W(b, W(a, E(2*r)))

    def into(t, i):
        for _ in range(i):
            t = H(t, "K")
        return t

    def L(a):
        if outer == "t":
            receive = into(("U", pad(W(E(r), E(2*r)), m)), n)
            part = put("U", pad(receive, m-1), pad(a, n+1))
            return into(part, len(spine(ps[-1])[1]))

        def slot(b):
            return into(("U", pad(b, n)), m)

        arity = len(spine(rs[0])[1])
        return W(into("U", n), H(slot(pad(a, arity+1)), slot(pad(E(4*r-2), m+1))))

    identity = H(L("K"), "K")
    project = W("K", ("K", E(r-1)))
    receiver = abstract("y", H(E(r-1), H(("f", "y"), "g")), identity, L, H)
    s = H(W(project, receiver), E(len(spine(rs[0])[1])))
    counts = []
    for term, target in [(identity, "x"), (L("f"), ("x", "f")),
                         (H("f", "g"), ("f", ("g", "x"))),
                         (s, (("f", "x"), ("g", "x")))]:
        actual, steps = evaluate((term, "x"), body, r)
        assert actual == target, (body, actual, target)
        counts.append(steps)
    return counts


def check():
    print("P supplied at depth r+1. Counts by outer binder and maximum contractions per witness.")
    print("x  t  b   identity  exchange  composition  S")
    for n in range(2, 7):
        cases = Counter()
        totals = []
        for body in bodies(1, 1, n):
            a, args = spine(body)
            if a == "x":
                continue
            for i, child in enumerate(args[:-1]):
                b, qs = spine(child)
                if b == "x" or not qs or qs[-1] != "x" or (not i and a == "t"):
                    continue
                assert {a, b} == {"t", "b"}
                cases[a] += 1
                totals.append(test(body, a, args[:i], qs[:-1], args[i+1:]))
        print(n, cases["t"], cases["b"], *map(max, zip(*totals)))
    v = (("b", ("t", "x")), ("x", "x"))
    # Dormant on inert inputs, activated via self-application.
    z = ("U", "f")
    y = ("x", "x")
    assert evaluate(put(z, "x", "x"), v, 1)[0] == put("x", ("f", "x"), y)
    assert evaluate(put(z, z, "x"), v, 1)[0] == put("f", "x", ("f", y), (y, y))
    print("Conditional witnesses and activation control passed")


if __name__ == "__main__":
    check()
