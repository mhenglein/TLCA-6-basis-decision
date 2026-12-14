"""Raw head controls for U a b z = b z R[z] (a z) z.

Hash-cons the terms, cache completed head traces and charge their full
unshared cost. Fail on cycles or resource limits. Neither is an exclusion.
"""
import sys
from functools import cache
if not __debug__:
    raise RuntimeError('enable assertions')
sys.setrecursionlimit(5000)
sys.tracebacklimit = 5

def check(h, mixed=False):
    n = []
    ids = {}
    memo = {}
    running = set()

    def node(t):
        if t not in ids:
            ids[t] = len(n)
            n.append(t)
        assert len(n) < 330000
        return ids[t]
    K, U, X, Z, F, Y = map(node, 'KUXZFY')

    def ap(t, *args):
        for a in args:
            t = node((t, a))
        return t

    def pad(j, t):
        assert j >= 0
        for _ in range(j):
            t = ap(K, t)
        return t

    def square(t, j):
        for _ in range(j):
            t = ap(t, t)
        return t

    def block(t):
        if not mixed:
            return square(t, h)
        # Each branch may choose a different erased argument.
        b = 6 if h % 2 else 7
        base = square(t, b)
        left = base
        for i in range((h - b - 1) // 2):
            junk = ap(t, ap(t, t)) if i % 2 else t
            left = ap(left, base, junk)
        return ap(left, ap(base, base, ap(t, t)))

    def wh(t):
        if t in memo:
            return memo[t]
        if type(n[t]) != tuple:
            return (t, (), 0)
        assert t not in running, ('cycle', t)
        running.add(t)
        op, tail = n[t]
        a, st, i = wh(op)
        st += (tail,)
        if a == K and len(st) == 2:
            a, st, j = wh(st[0])
            i += j + 1
        elif a == U and len(st) == 3:
            u, b, z = st
            a, st, j = wh(ap(b, z, block(z), ap(u, z), z))
            i += j + 1
        memo[t] = (a, st, i)
        running.remove(t)
        return memo[t]

    def test(lhs, rhs, name):
        a, s, i = wh(lhs)
        b, t, j = wh(rhs)
        while a == K and b == K and (len(s) == len(t) == 1):
            a, s, ii = wh(s[0])
            b, t, jj = wh(t[0])
            i += ii
        assert (a, s) == (b, t), (name, n[a], len(s), n[b], len(t), i)
        return i

    def W(f, g):
        return ap(U, f, pad(2, g))

    def A(v):
        return ap(U, pad(1, v), K)

    def append3(c, v):
        return ap(U, pad(1, v), c)

    def append4(c, v):
        return W(c, ap(U, pad(1, v)))

    def plain(width, first):
        assert (width - 2) % 3 == 0
        c = A(first)
        for _ in range((width - 2) // 3):
            c = append3(c, K)
        return c
    H = ap(U, K, pad(2, U))
    p = ap(U, K, pad(1, K))
    assert h >= 7
    t = 3 if h % 2 == 1 else 4
    b = t + 3
    d, dd, dr = (h + 53, h + 123, 2 * h + 200)
    s = dr
    k = s + 7
    v0 = plain(11, pad(d + 21, K))
    v2 = pad(dd, K)
    C0 = plain(11, pad(dr, K))
    C0 = append4(append4(C0, K), K)
    Lr = W(ap(U, pad(1, K)), C0)
    x = pad(5, X)
    r = W(Lr, ap(U, x))
    y = pad(t, r)
    uy = ap(U, y)
    slots = {}
    controls = [29, dd - 24, dr - 33]
    if t == 4:
        controls.append(dr - h - 47)
    controls.extend([42, 53, dd])
    for i, j in enumerate(controls, 1):
        slots[j] = pad(k - j - 2 + 3 * i - 2, K)
    slots[dr - 36] = pad(k - (dr - 36) - 4, K)
    slots[d + 1] = pad(k - (d + 1) - 2 + s - 1, K)
    for i in range(b + 1):
        j = s - 3 * i
        slots[j] = pad(k - j - 2 + 3 * i - 1, K if i == b else H)
    C = A(v0)
    pos = 3
    for target in sorted(slots):
        delta = target - pos
        fours = delta % 3
        threes = (delta - fours * 4) // 3
        assert threes >= 0 and delta >= 3 and (delta != 5)
        for i, f in enumerate([append4] * fours + [append3] * threes):
            C = f(C, slots[target] if i == threes + fours - 1 else K)
        pos = target
    L = W(ap(U, pad(1, v2)), C)
    q = W(L, uy)

    def send(stages, z):
        for f in reversed(stages):
            z = W(f, z)
        return z
    G = send([K] * t + [U, K, K, ap(U, L)], p)
    P = send([K] * (t - 2) + [ap(U, Lr)], G)
    stages = [K] * 5 + [U] + [K] * (4 - t)
    while stages:
        P = send(stages[-(t - 2):] + [P], G)
        stages = stages[:-(t - 2)]
    D = W(P, A(pad(25, K)))

    def table():
        for i, z in enumerate([pad(i, r) for i in range(1, t + 1)] + [pad(i, uy) for i in range(3)], 1):
            test(ap(q, z), pad(3 * i - 2, K), 'q control ' + str(3 * i - 2))
        test(ap(q, r), pad(t - 1, r), 'q r')
        v = q
        for i in range(b + 1):
            if i == 0:
                test(ap(q, q), ap(H, q), 'q q')
            elif i < b:
                test(ap(q, v), pad(3 * i - 1, H), 'q v' + str(i))
            else:
                test(ap(q, v), pad(3 * i - 1, K), 'q vh')
            v = ap(H, v)
    table()
    test(ap(G, r, *[F] * (t - 1), pad(25, K), F, X, Y, K, Z), ap(X, Z), 'G')
    # Test the literal probe, distinct fillers and extra sentinels.
    a = test(ap(D, X, Y, F), X, 'saturated')
    bcost = test(ap(D, X, Y, F, Z), ap(X, Z), 'sentinel')
    assert a == bcost
    test(ap(D, X, Y), pad(1, X), 'one input short')
    test(ap(D, F, X, X), F, 'literal probe')
    test(ap(D, F, X, Y, U, K), ap(F, U, K), 'two extra')

    @cache
    def leaves(t):
        if type(n[t]) != tuple:
            return 1
        return sum((leaves(i) for i in n[t]))
    print('mixed' if mixed else 'perfect', h, len(slots), leaves(D), a, len(n))
if __name__ == '__main__':
    print('tree height requests leaves grouped_calls interned_terms')
    for height in (7, 8, 9, 10, 19, 20):
        check(height)
    for height in (7, 8, 11, 12, 17, 18):
        check(height, True)
