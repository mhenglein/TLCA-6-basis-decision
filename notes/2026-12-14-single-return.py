"""Literal controls for the closed exchange obstruction and its scope.

Each test builds the row, substitutes the three actual operands at every
U step and observes a head. No test expands by a proved word equation.
"""
from collections import Counter
from itertools import product
from runpy import run_path

lib = run_path("notes/2026-12-14-single-direct.py")
put, subst, pad = (lib["lib"][x] for x in ("put", "subst", "pad"))
K, U, X, F = "K", "U", "X", "F"
t = "t"
square = (t, t)
triple = (square, t)
bent = ((t, square), t)


def expose(rule, p, args, limit=80):
    stack = list(reversed(args))
    for i in range(limit):
        while isinstance(p, tuple):
            p, q = p
            stack.append(q)
        if p == K and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == U and len(stack) >= 3:
            p = subst(rule, {"t": stack.pop(), "b": stack.pop(), "x": stack.pop()})
        else:
            return p, stack[::-1], i
    return None


def word(a, letters, z="x"):
    for v in letters:
        z = (a, z) if v == "L" else (z, a)
    return z


def rows():
    for w, ps, ts in product(
            ("LLLD", "LLLLD", "LLDLLLLD", "LLLLLDD", "LLLDDLD"),
            ((t, t), (square, bent), (triple, t, square)), ((), (square,))):
        yield "last", put("b", *ps, word(t, w), t, *ts)
    for w, ps in product(("LLLLDD", "LLLLLDDLD", "LLLLLLDDDLD"), ((), (t,))):
        yield "short", put("b", *ps, word(t, w), t)
    for a, b, p in product((t, square, triple), (t, bent), (0, 1)):
        # Extra right steps before, between and after two different sections.
        z = ("x", square) if p else "x"
        first = word(a, "LLDL", z), (a, (a, a))
        second = word(b, "L", (first, triple)), (b, b)
        yield "sections", put("b", bent, triple, square, (second, t), (a, b)[p], square)
    for a in (t, square, bent):
        for d in (square, triple):
            suffix = subst(d, {"t": a})
            yield "internal", put("b", t, square, ((a, "x"), suffix), a)


def sample():
    pool = [p for n in range(1, 5) for p in lib["programs"](n)]
    prefixes = [(), (F,), (F, F), (K, F), (U, K, F), (F, K, F), (K, F, F)]
    counts = {}
    seen = set()
    for tag, rule in rows():
        assert rule not in seen
        seen.add(rule)
        c = counts.setdefault(tag, Counter())
        c["rules"] += 1
        for p in pool:
            normal = expose(rule, p, [])
            if normal and normal[:2] == (U, []):
                c["U"] += 1
                continue
            first = [expose(rule, p, (X, *l)) for l in prefixes]
            c["trials"] += len(first)
            c["unknown"] += first.count(None)
            if not any(v and v[0] == X for v in first):
                continue
            c["visible"] += 1
            for l, v in zip(prefixes, first):
                if v and v[0] == X:
                    c["direct"] += 1
                    continue
                # An inert head different from X stays there on every extension.
                assert not v or v[0] in (K, U)
                later = expose(rule, p, (X, *l, *([K]*16)))
                assert not later or later[0] in (X, K, U)
                c["extended" if later and later[0] == X else "extension_unknown"] += 1
    keys = "rules U trials unknown visible direct extended extension_unknown".split()
    print("group", *keys)
    for tag, c in counts.items():
        assert c["visible"]*len(prefixes) == c["direct"]+c["extended"]+c["extension_unknown"]
        print(tag, *(c[k] for k in keys))


def outside():
    def pair(label, rule, p, success, fail):
        h = expose(rule, p, ())
        a = expose(rule, p, (X, *success), limit=200)
        b = expose(rule, p, (X, *fail), limit=200)
        assert h and h[:2] != (U, [])
        assert a and a[0] == X and b and b[0] == F
        print("outside", label, a[0], len(a[1]), b[0], len(b[1]))

    rule = put("b", t, t, word(t, "LDL"), t)
    pair("ending-L", rule, put(U, U, pad(K, 2)), (K, F, F), (F, F))
    # Two coefficients are used in succession without a matching D between them.
    inner = word(t, "LD")
    middle = ((bent, triple), (bent, inner)), t
    rule = put("b", t, t, t, middle, t)
    pair("unmatched-coefficients", rule, put(U, (U, pad(U, 12)), pad(K, 3)),
         (F, K, F), (F, F, F))


def separation(m, r):
    j = r+2
    rule = put("b", *([t]*m), word(t, "L"*j+"D"), *([t]*r))

    def W(a, b):
        return put(U, a, pad(b, m))

    def Z(i, b):
        for _ in range(i):
            b = W(K, b)
        return b

    def E(h):
        return Z(h-1, K) if h else Z(m+r, (U, K))

    probes = [0, 1, 2, m+r, (r+3)*r]
    steps = []
    for d in probes:
        out = expose(rule, E(d), (X, *range(d), F, K), limit=50000)
        assert out and out[:2] == (X, [F, K])
        steps.append(out[-1])
    L = Z(r+1, W(E(m), W((U, F), E((r+3)*r))))
    out = expose(rule, L, [X, 0, 1], limit=50000)
    assert out and out[:2] == (X, [F, 0, 1])
    print("separate", m, r, *steps, out[-1])


if __name__ == "__main__":
    sample()
    outside()
    print("case m r E0 E1 E2 E(m+r) E((r+3)r) exchange")
    for m, r in [(2, 1), (2, 2), (3, 1), (4, 3), (6, 2), (5, 7), (9, 12)]:
        separation(m, r)
