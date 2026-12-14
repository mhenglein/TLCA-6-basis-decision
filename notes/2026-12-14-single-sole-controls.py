"""Literal K,U controls for SingleSole{Triple,...,Criterion} at physical r=1.
No symbolic phase, padding, appender, projection or receiver rewrites.
Build the exact stage lists including their control stack. For d>=2 the
existentials in high, down and reach are witnessed by explicit K towers
and positive/negative shifts, with a closed depth receiver. No η or
surplus on either open test. Component-only cases at d=1 stop
at the shift calculation and require no projection hypothesis.
"""
from sys import argv

if not __debug__:
    raise RuntimeError('run with assertions enabled')

K, U, X, F, G = 'KUXFG'
CAP = 1200000
SIZE = 65000


class Unknown(Exception):
    pass


def run(w, only='', compact=False):
    assert set(w) == {'L', 'D'}
    J = w.count('L')
    D = w.count('D')
    d = J - D
    P = J + D
    assert d >= 1 and all((2 * w[:i].count('L') >= i for i in range(P + 1)))
    lam = 1 if w.endswith('L') else 2
    u = w[:w.rfind('DD') + 2] if 'DD' in w else ''
    assert not u or u.endswith('DDD')
    rem = w[len(u):].replace('LD', 'B').replace('L', 'A')
    assert rem.startswith('A') and 'D' not in rem
    widths = []
    for ch in rem:
        if ch == 'A':
            widths.append(2)
        else:
            widths[-1] = 1 + lam + (J + 1) * (widths[-1] - 1) + D
    if max(widths) > SIZE:
        raise Unknown('selector size')

    def pad(k, x):
        assert k >= 0
        for _ in range(k):
            x = (K, x)
        return x

    def rho(a, x, word=w):
        for ch in word:
            x = (a, x) if ch == 'L' else (x, a)
        return x

    def head(node, more=()):
        st = list(reversed(more))
        for n in range(CAP):
            while isinstance(node, tuple):
                node, y = node
                st.append(y)
            if len(st) > 2 * SIZE:
                raise Unknown((n, 'stack'))
            if node == K and len(st) >= 2:
                node = st.pop()
                st.pop()
            elif node == U and len(st) >= 3:
                a, node, x = (st.pop(), st.pop(), st.pop())
                st.append(a)
                st.append(rho(a, x))
            else:
                return (node, st[::-1], n)
        raise Unknown(('fuel', len(st)))
    h, ls, _ = head(rho(U, X, u))
    assert h == X
    t = len(ls)
    groups = len(widths) - 1
    qs = [h - 1 for h in widths]
    assert groups + 1 <= d and groups + 3 <= P
    small = t + P - (groups + 3)
    seed = ((U, (U, K)), (U, K))

    def sel(p):
        p = pad(qs[0], p)
        for q in qs[1:]:
            p = pad(q, (U, pad(lam, p)))
        return p

    def phase(p):
        return [U, (U, pad(lam, sel(p)))]

    def operate(seq, x):
        for p in seq:
            x = rho(p, x)
        return x

    def wrap(a, b):
        return ((U, a), b)

    def build(seq, b):
        if len(seq) > SIZE:
            raise Unknown(('build', len(seq)))
        for a in reversed(seq):
            b = wrap(a, b)
        return b
    # SingleSoleGain.adjacent in actual stage order. The final K of
    # the reversed upper control list is first in the stage list.
    amount = (D + 2) * small + 2 * D + 2
    q0 = phase(K)
    q2 = phase((U, K))
    qs3 = phase(seed)
    low = q0 + q2 * (D + 1)
    high = [K] + qs3 + q0 * (D + 1)

    def correct(i):
        assert i >= 0
        if not i:
            return []
        # congruence d (i + (d-1)*amount), then many using sum m j.
        total = i + (d - 1) * amount
        j = -total % d
        m = (total + j) // d
        assert total + j == m * d and 0 <= j < d
        return [K] * m + high * j + low * (d - 1 - j)
    h = J * (P + 2) + D + 1
    cut = J * (h + 1) + D - 1 if lam == 1 else P - 1

    def put(p):
        return correct(cut) + ([wrap(seed, (U, p))] if lam == 1 else [(U, p)])

    def apply(p):
        return correct(t) + [U] + put(sel(p)) + put(K) * (groups + 1)

    def shift(i):
        return apply(U) * 2 + put(K) + put(pad(i, K)) + put(K) * 3
    # Twin's i,j are numbers before and after the designated pair,
    # counted with one input already supplied to rho_(U p).
    i = w.index('LL') + 1
    j = P - i - 1
    assert j >= 0
    a, b = (shift(i + 1), shift(i))
    m = len(a)
    assert m == len(b) == 2 * len(apply(U)) + 5 * len(put(K))
    print('word', w, 'q', qs, 't', t, 'gains', small, amount, 'put/apply', len(put(K)), len(apply(U)), 'twin i,j', i, j, 'shift stages', m, flush=True)
    if not only:
        # Only extra names in these component equations are explicit
        # trigger or order checks. Check both positions even for j=0.
        checks = 0
        peak = 0

        def arity(seq, args, size, last):
            nonlocal checks, peak
            hd, st, c = head(operate(seq, X), args)
            assert hd == X and len(st) == size and (st[-len(last):] == last), (hd, len(st), size, c)
            checks += 1
            peak = max(peak, c)
        end = ['A', 'B']
        for seq, q in [(q0, small), (q2, small + 2), (qs3, small + P + 3), (low, amount), (high, amount + 1)]:
            arity(seq, ['trigger'] + end, 3 + q, end)
        for n in sorted({0, t, cut, 1, 2, d, d + 1}):
            arity(correct(n), ['trigger'] * n + end, 2, end)
        for k in sorted({i, w.rindex('LL') + 1}):
            left = P - k - 1
            arity(shift(k), end, left + 4, end)
            arity(shift(k + 1), end, left + 3, end)
        print('components', checks, 'peak', peak, flush=True)
    if d == 1:
        return
    # At physical d>1, K has depth 1 and wrapping by U K raises depth
    # by d-1 with the actual outer binder. Realize Deep explicitly.

    def tower(bound):
        n = (bound - 1 + d - 2) // (d - 1)
        depth = 1 + n * (d - 1)
        assert depth >= bound
        return (build([K] * n, K), depth)

    def receiver(n):
        # SingleWordShift.high 1 and high n. The target appender width
        # is J*high-D-R-n. B is the decrement from high 1.
        dec, dh = tower(3)
        B = J * dh - D - 1
        top, th = tower(n + 2)
        target = J * th - D - 1 - n
        assert target >= 0 and B > 0
        # SingleSoleShift.up: consecutive shifts m+j+1 and m+j+2;
        # construct one explicit upward/downward path instead of
        # extracting a proof of periodicity.
        A = m + j + 1
        ups = max(B - 1, (target - (P + 2) + A - 1) // A)
        highnum = (target - (P + 2) - ups * A) % B
        if compact:
            choices = []
            for u0 in range(1, ups + 1):
                for r0 in range(B):
                    y = target + J * (d - 1) * r0
                    inc = (y - (P + 2) - u0 * A) % B
                    if inc <= u0 and y <= P + 2 + u0 * A + inc:
                        choices.append((u0, inc, r0, y))
            if choices:
                ups, highnum, r0, target = min(choices)
                top, th = tower(th + (d - 1) * r0)
                assert target == J * th - D - 1 - n
        assert highnum <= ups
        wide = P + 2 + ups * A + highnum
        dn = (wide - target) // B
        assert dn >= 0 and wide - dn * B == target
        if ups * m + dn > SIZE:
            raise Unknown(('layout', ups * m + dn))
        app = build(a * (ups - highnum) + b * highnum, seed)
        # W(dec,...) is one descending step. Repeating it puts the
        # resulting appender at the requested width.
        app = build([dec] * dn, app)
        return (wrap(top, app), (target, B, ups, highnum, dn))
    for name, pi in [('exchange', put(F)), ('composition', apply(G) + apply(F))]:
        if only and only != name:
            continue
        n = len(pi)
        try:
            rec, layout = receiver(n)
            tree = build(pi, rec)
            def leaves(rec):
                atoms = set()
                todo = [rec]
                seen = set()
                while todo:
                    p = todo.pop()
                    if type(p) == tuple:
                        if id(p) in seen:
                            continue
                        seen.add(id(p))
                        todo.extend(p)
                    else:
                        atoms.add(p)
                return atoms
            assert leaves(rec) == {K, U}
            assert leaves(tree) == ({K, U, F} if name == 'exchange' else {K, U, F, G})
            hp, sp, proj = head(rec, [X] + list(range(n)))
            assert hp == X and (not sp)
            hd, st, steps = head(tree, [X])
            assert len(st) == 1, (hd, len(st))
            y, tail, z = head(st[0])
            if name == 'exchange':
                assert hd == X and y == F and (tail == [])
                z2 = 0
            else:
                assert hd == F and y == G and (len(tail) == 1)
                q, end, z2 = head(tail[0])
                assert q == X and (not end)
            print('PASS', name, 'n', n, 'layout', layout, 'rec', proj, 'head', steps, 'total', steps + z + z2, flush=True)
        except Unknown as e:
            print('UNKNOWN', name, n, e, flush=True)

if __name__ == '__main__':
    samples = "LLDLDL LLDLLDLD LLDLL LLLDLLD LLD LLLDDDL LLLDDDLLDL+ LDLLLDDDLLLD LLLD LLLDL+".split()
    for u in argv[1:] or samples:
        op, _, only = u.partition(':')
        w = op.rstrip('+')
        try:
            run(w, only, w != op)
        except Unknown as e:
            print('UNKNOWN', w, e, flush=True)
