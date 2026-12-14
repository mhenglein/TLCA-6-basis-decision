"""Conditional controls on both orders. Decimal atoms are supplied wrappers.
Use only raw head contraction and explicit K,U programs otherwise.
"""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-check.py")
ap, pad, spine, subst = (lib[k] for k in ("put", "pad", "spine", "subst"))
K, U, X = "K", "U", "X"
z = "x"


def degree(p):
    return len(spine(p)[1])


def paths(t, path=()):
    if isinstance(t, str):
        yield t, path
    else:
        for j, p in enumerate(t):
            yield from paths(p, path+(j,))


def wrapper(d):
    assert d > 0 and d % 2
    return str(d)


def control(b_outer, ps, qs, rs, mode):
    m, n, r = len(ps), len(qs), len(rs)
    assert r and (b_outer or m)
    a, b = ("b", "t") if b_outer else ("t", "b")
    body = ap(a, *ps, ap(b, *qs, z), *rs)

    def W(a, b):
        a, b = pad(a, n), pad(b, m)
        return ap(U, a, b) if b_outer else ap(U, b, a)

    def chain(v, *ops):
        for p in reversed(ops):
            v = W(p, v)
        return v

    def head(t, expected=X):
        st = []
        for i in range(2_000_000):
            while isinstance(t, tuple):
                t, p = t
                st.append(p)
            if t == K and len(st) >= 2:
                t = st.pop()
                st.pop()
            elif t == U and len(st) >= 3:
                t = subst(body, {"t": st.pop(), "b": st.pop(), "x": st.pop()})
            elif t.isdecimal() and st:
                t = pad(st.pop(), int(t))
            else:
                assert t == expected, (t, len(st), expected)
                return list(reversed(st)), i
        raise RuntimeError("No conclusion within control budget")

    def bare(p, d):
        args, steps = head(ap(p, X, *(["w"]*d)))
        assert not args
        return steps

    def C(a):
        return pad(a, degree(qs[0]))

    def send(a):
        if b_outer:
            return chain((U, pad(a, n+1)), *([K]*m))
        v = ap(U, pad((U, pad(K, m)), m-1), pad(C(a), n+1))
        return chain(v, *([K]*degree(ps[-1])))

    if mode == "gap":
        # No wrapper primitive is used. Both probes use the same tree shapes.
        if b_outer:
            assert m and degree(ps[0]) > 0
            s = r*(m+1)
            size, j = s+m+2*r, s+m+1

            def test(a):
                return chain(ap(U, K, K), U, *([K]*m), (U, pad(send(a), n)))
        else:
            assert m > 1 and n and degree(ps[1]) > 0
            k = n+2*r-1+r*degree(ps[-1])
            j = n+m+degree(ps[0])
            size = j+3*r+k

            def test(a):
                return chain(ap(U, (K, K), K), *([K]*n), (U, K),
                             *([K]*m), U, *([K]*n), (U, pad(send(C(a)), m)))
        assert 2 <= j < size
        counts = [len(head((test(pad(K, s-1)), X))[0]) for s in (j, j+size-1)]
        assert counts[0]-counts[1] == size-1
        return

    if mode == "period":
        def shifted(p, shift):
            assert 0 <= shift <= 101
            bare(p, 101-shift)
        e = wrapper(101)
        if b_outer:
            shifted(W(e, (U, K)), m+2*r)
            shifted(W(e, ap(U, K, pad(K, m+1))), degree(rs[0])+2*r-2)
        else:
            shifted(W(K, W(e, U)), m+3*r-2)
            shifted(W(e, (U, pad(K, m))), n+2*r-1)
            if n:
                shifted(W(e, ap(U, pad(K, m), K)), degree(qs[0])+n+2*r-2)
            for i, p in enumerate(ps):
                shifted(W(e, ap(U, pad(K, i), K)), degree(p)+m+2*r-i-1)
        return

    assert r % 2 and m % 2 == n % 2 == int(not b_outer)

    def G(a, b, c):
        return chain(wrapper(3*r), c, b, a)

    def compose(ops):
        assert len(ops) % 2
        v = ops[-1]
        for i in range(len(ops)-3, -1, -2):
            v = G(ops[i], ops[i+1], v)
        return v

    if b_outer:
        assert degree(rs[0]) % 2 == 0
        def S(a):
            return compose([(U, pad(a, n))]+[K]*m)
        p = compose([U]+[K]*n)

        def L(a):
            h = S((K, pad(wrapper(5*r-2), m)))
            return W(p, W(h, S((K, pad(a, degree(rs[0]))))))
        assert len(head((W(U, S((K, pad(K, m)))), X))[0]) == n+3*r-2
    else:
        assert degree(ps[-1]) % 2 == 0 and degree(qs[0]) % 2
        q = n+2*r-1+r*degree(ps[-1])+r*(n+2)

        def L(a):
            return chain(send(a), *([K]*n), (U, pad(wrapper(q), m)))

    [value], _ = head((L("a"), X))
    assert not head(value, "a")[0]
    [position] = [s for v, s in paths(L("a")) if v == "a"]
    assert len(position) % 2 == 0
    if mode == "exchange":
        return

    def abstract(t):
        # Build a literal new term with the only y occurrence abstracted.
        counts = {}
        def count(s):
            if id(s) not in counts:
                counts[id(s)] = int(s == "y") if isinstance(s, str) else sum(map(count, s))
            return counts[id(s)]
        assert count(t) == 1
        ops = []
        while isinstance(t, tuple):
            a, b = t
            if count(a):
                ops.append(L(b))
                t = a
            else:
                ops.append(a)
                t = b
        assert t == "y"
        return compose(ops)

    base = W(L(K), wrapper(3*r))
    if b_outer:
        j = U, pad(L("y"), n)
        u = K if m else L(base)
        v = pad(W(L("y"), base), m-1) if m else j
    else:
        j = L(pad(L("y"), n))
        u = U
        v = pad(W(L("y"), base), m)
    pair = abstract(G(j, u, abstract(v)))
    operands, _ = head(ap(pair, "a", "b", X))
    assert len(operands) == 3
    for term, tag in zip(operands, ["a", "b", K], strict=True):
        assert not head(term, tag)[0]

    def capacity(p):
        return 0 if isinstance(p, str) else max(degree(p), *(capacity(c) for c in p))
    cap = capacity(body)
    marker = K
    for _ in range(cap):
        marker = abstract(G(marker, K, (pair, "y")))

    left, right = [K, wrapper(3), K], [K, (K, K)]
    def peel(p):
        j = cap-degree(p)
        return [K]*(j+1)+left*j

    times = []
    for tag, path in paths(body):
        if len(path) % 2 == int(tag != "b"):
            continue
        start = ap(U, *((marker, "y" if v == tag else K) for v in "tbx"))
        data, at = peel(body), body
        for edge in path:
            at = at[edge]
            data += right+peel(at) if edge else left
        assert at == tag
        ident = abstract(ap(start, *data))
        times.append(bare(W(ident, wrapper(2*r+1)), r+1))
    assert times
    return m, n, r, cap, len(times), max(times)

def check():
    from random import Random
    rng = Random(1)
    def block(n):
        return ap(z, *(rng.choice([z, (z, z)]) for _ in range(n)))
    def any_blocks(n, lo=0):
        return [block(rng.randrange(lo, 4)) for _ in range(n)]
    def matching(n, j):
        return [block(2*rng.randrange(2)+(i+j)%2) for i in range(n)]

    counts = dict(gap=0, period=0, exchange=0)
    for outer in (True, False):
        for m in range(int(not outer), 5):
            for n in range(4):
                for r in range(1, 5):
                    control(outer, any_blocks(m), any_blocks(n), any_blocks(r), "period")
                    counts["period"] += 1
                    if (outer and m) or (not outer and m > 1 and n):
                        for _ in range(3):
                            control(outer, any_blocks(m, 1), any_blocks(n), any_blocks(r), "gap")
                            counts["gap"] += 1
        for m in range(int(not outer), 5, 2):
            for n in range(int(not outer), 5, 2):
                for r in (1, 3, 5):
                    for _ in range(3):
                        control(outer, matching(m, int(outer)), matching(n, int(not outer)),
                                matching(r, 0), "exchange")
                        counts["exchange"] += 1
    assert counts == dict(gap=300, period=144, exchange=117)
    print("Closed gap probes, no extra primitive", counts["gap"])
    print("With supplied odd wrappers, period and exchange tests",
          counts["period"], counts["exchange"])
    print("Decoder with supplied odd wrappers (outer,m,n,r,capacity,paths,max steps)")
    sq = z, z
    t = sq, z
    for outer, ps, qs, rs in [
        (True, [], [], [t]),
        (True, [], [sq, z], [z, z, t]),
        (True, [sq, t], [sq, z], [z, sq, z]),
        (False, [z], [sq], [sq]),
        (False, [t], [sq], [z]),
        (False, [z, sq, z], [sq, z, sq], [z, sq, sq]),
    ]:
        print(("b" if outer else "t", *control(outer, ps, qs, rs, "decoder")))


if __name__ == "__main__":
    check()
