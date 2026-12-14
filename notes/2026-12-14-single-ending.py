"""Test literal K and U steps with one or more D's before a final run
of L's. A timeout is UNKNOWN. Positive tests require every readback.
"""
from functools import lru_cache
from itertools import product
from runpy import run_path

lib = run_path("notes/2026-12-14-single-return.py")
put, subst, expose, word = (lib[key] for key in ("put", "subst", "expose", "word"))
K, U, X, F = "K", "U", "X", "F"


def rule(m, r, w):
    return put("b", *(["t"]*m), word("t", w), *(["t"]*r))


def negative():
    programs = lib["lib"]["programs"]
    pool = [p for i in range(1, 5) for p in programs(i)]
    trees = [subst(p, {K: K, U: U, "f": X}) for p in pool]
    pure = [p for p in trees if "X" not in repr(p)]
    counts = {}
    for m, r, w in product((2, 3), (1, 4), ("LDL", "LLDL", "LLLDLL", "LLDDLDL", "LDDLDLLL")):
        row = rule(m, r, w)
        for name, candidates, args, depth in (
            ("turn", pure, [F, X], 1),
            ("composition", trees, [F], 2),
        ):
            for p in candidates:
                u, xs = p, args
                for i in range(depth+1):
                    result = expose(row, u, xs, limit=96)
                    if result is None:
                        label = "unknown"
                        break
                    t, ys, _ = result
                    if i == depth:
                        assert (t, ys) != (F, [])
                        label = "payload"
                        break
                    if t != X or len(ys) != 1:
                        label = f"miss{i}"
                        break
                    u, xs = ys[0], []
                key = name, label
                counts[key] = counts.get(key, 0)+1
    print("20 negative rules, trees of up to four leaves, at most 96 steps per head")
    for (name, label), count in sorted(counts.items()):
        print(name, label, count)


def outside():
    for m in (0, 1):
        row = rule(m, 1, "LLDL")
        t, ls, _ = expose(row, put(U, (U, F), U), [X, X])
        assert t == X
        print("outside, short leading list", m, "head", t, len(ls))
    row = rule(2, 1, "LLLDDL")
    v = word(U, "LLLDDL", lib["pad"](F, 13))
    t, ls, _ = expose(row, v, [lib["pad"](X, 3), K])
    assert t == X and len(ls) == 1 and expose(row, ls[0], [])[:2] == (F, [])
    print("outside, multiple D", t, F)


def positive(m, r, w):
    row = rule(m, r, w)
    U, K, x, f, g = 'UKxfg'
    J = w.count('L')
    D = w.count('D')
    B = w.count('LD')
    k = len(w) - len(w.rstrip('L'))
    M = m + r
    q = J - D - r
    t = 2 * (J - k) * (M - 1) + D - B
    T = J * M + 2 * J * (M - 1) + 2 * D + 2 * r - B
    assert all((w[:i].count('L') >= w[:i].count('D') for i in range(len(w) + 1)))
    assert m >= 2 and r >= 1 and (q > 0) and w.rstrip('L').endswith('DD') and k

    def Cn(coef, n, y):
        for i in range(n):
            y = (coef, y)
        return y

    def pad(n, y):
        assert n >= 0
        return Cn(K, n, y)

    def W(a, b):
        return ((U, a), pad(m, b))
    seed = W((U, K), (U, K))
    s = J * M + D + M + r

    def up(b, z):
        return W(U, W((U, z), b))

    @lru_cache(None)
    def E(h):
        assert h >= 0
        # Select a residue with at most q−1 shifts.
        b = seed
        j = (-h - s - (q - 1) * (T - 1)) % q
        for i in range(q - 1):
            b = up(b, Cn(U, k, U) if i < j else U)
        d = s + (q - 1) * (T - 1) + j + h
        assert d % q == 0 and d > 0
        for i in range(d // q):
            b = W(K, b)
        return b

    def chain(n, h, b):
        assert n >= 1 and h >= 1 and (J * h >= n * D)
        for i in range(n - 1):
            b = W(E(0), b)
        return W(E(h), b)

    def L(l, p):
        return chain(J - 1, M + D, W((U, p), E(J * r + l - 1)))

    def P(i, l, p):
        if i == k - 1:
            return W(U, L(l + r - 1, pad(M, p)))
        return chain(J, D, P(i + 1, l + J * r - 1, L(0, pad(M, p))))

    def iterate(n, p):
        for _ in range(n):
            p = P(0, 0, p)
        return p

    def Q(l, p):
        return chain(J, t + D, P(0, l + J * r, iterate(J - 1, p)))

    def H(p):
        return P(1, 0, p) if k >= 2 else W(U, Q(r, p))

    def G(p):
        return chain(J, t + D, P(0, J * r, iterate(J - 2, H(p))))
    a = L(0, pad(M, Q(J + D - 2, g)))
    compose = G(W(a, Q(r, f)))
    calls = 0

    def hnf(p, args):
        nonlocal calls
        result = expose(row, p, args, limit=5000000)
        assert result, 'UNKNOWN'
        head, stack, steps = result
        calls += steps
        return (head, stack)

    def read(z, ls, key):
        if type(key) is tuple:
            y, st = hnf(z, ls)
            assert y == key[0] and len(st) == 1, (y, len(st), key)
            return read(st[0], [], key[1])
        y, st = hnf(z, ls)
        assert y == key and (not st), (y, len(st), key)
    for z, n in [(seed, s), (up(seed, U), s + T - 1), (up(seed, Cn(U, k, U)), s + T)]:
        y, st = hnf(z, [x])
        assert y == x and len(st) == n, (y, len(st), n)
    for i in [0, 1, 2, 10]:
        read(E(i), [x] + list(range(i)), x)
        read(L(i, f), [x] + list(range(i)), (x, f))
        read(Q(i, f), [x] + list(range(i)), (f, x))
    read(G(f), [x], (f, (U, x)))
    c = calls
    read(compose, [x], (f, (g, x)))
    print(m, r, w, q, k, t, T, calls, calls - c)


def controls():
    print("positive m r word q k t T total-steps composition-steps")
    for spec in ((2, 1, "LLLDDL"), (2, 1, "LLDDLLL"), (2, 1, "LDLLLDDL"),
                 (3, 2, "LLLDDLL"), (2, 1, "LLLDDDLLL"), (3, 1, "LLLLLDDL")):
        positive(*spec)


if __name__ == "__main__":
    negative()
    outside()
    controls()
