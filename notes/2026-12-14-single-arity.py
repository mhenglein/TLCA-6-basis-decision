"""Finite arity stress tests and literal odd-prefix witnesses. No search verdicts."""
from collections import Counter
from itertools import product
from runpy import run_path

base = run_path("notes/2026-12-14-single-check.py")
put, pad, bodies = base["put"], base["pad"], base["bodies"]
V = (("b", ("t", "x")), ("x", "x"))


def head(term, m=None, limit=120):
    stack = []
    for i in range(limit):
        while isinstance(term, tuple):
            term, a = term
            stack.append(a)
        if term == "K" and len(stack) >= 2:
            term = stack.pop()
            stack.pop()
        elif term == "V" and len(stack) >= 3:
            a, b, z = stack.pop(), stack.pop(), stack.pop()
            term = b
            stack.extend(((z, z), (a, z)))
        elif term == "U" and len(stack) >= 3:
            a, b, z = stack.pop(), stack.pop(), stack.pop()
            term = b
            stack.extend([a, (a, z)] + [a]*m)
        else:
            return term, stack[::-1], i
    return None, None, limit


def arity():
    # Two kinds of active operands, plus an inert one.
    pools = [["K", "V", "f"]]
    for i in range(1, 4):
        pools.append([(a, b) for j in range(i) for a in pools[j] for b in pools[i-1-j]])
    args = ["f", ("K", "V"), put("V", "K", "K")]
    stats = Counter()
    for size in pools:
        for p in size:
            for k in range(5):
                for e in product(args, repeat=k):
                    a, r, _ = head(put(p, "x", *e))
                    if a == "x":
                        assert k <= len(r)+1
                        stats["equality" if k == len(r)+1 else "other x"] += 1
                    else:
                        stats["UNKNOWN" if a is None else "other head"] += 1
    assert stats["equality"] and stats["other x"]
    print("V bounded trials", stats.total(), sorted(stats.items()))
    pool = bodies(1, 1, 3)
    residual = [t for t in pool if base["early"](t) == "UNKNOWN"]
    good = [t for t in pool if base["early"](t) == "positive"]
    assert len(pool) == 280 and len(good) == 6 and residual == [V]
    print("V excluded by SingleArity.blocked, leaving six positive bodies out of 280")
    for p in good:
        print(p)


def odd(m):
    assert m % 2 == 1

    def call(a, b):
        return put("U", a, pad(b, m))

    h, a = pad("U", m+1), pad("K", m+1)
    q = call("U", ("U", h))

    def lift(g):
        return call(g, q)

    def more(g):
        return call(lift(g), ("U", h))

    def blocks(i):
        if i == 3:
            return more("U")
        if i == 5:
            return lift(lift("U"))
        return more(blocks(i-4))

    d = call("K", lift("K")) if m == 1 else call(blocks(m), ("U", a))
    return call("K", d)


def check():
    arity()
    counts = []
    for m in range(1, 50, 2):
        p = odd(m)
        f, r, n = head(put(p, "x", "y", "z"), m=m, limit=500_000)
        assert f == "x" and not r
        leaves = list(base["offsets"](p))
        assert {v for v, _ in leaves} == {"K", "U"}
        counts.append((m, len(leaves), n))
    print("25 closed odd-prefix controls (prefix length, leaves, contractions)")
    print(counts[:4], "...", counts[-1])


if __name__ == "__main__":
    check()
