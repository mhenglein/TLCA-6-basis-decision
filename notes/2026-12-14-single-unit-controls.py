"""Literal beta controls for SingleUnitAction.deep, using UnitFill's
Bp(K) terminal and all programmed controls. A DAG entry memoizes the
number of grouped literal K,U reductions ending in an unsaturated K,
unsaturated U, or inert head. Congruence permits the same contraction
under any pending arguments. The only extra reductions are the D-created
K redexes in K stages and the same memoized reduction inside actual
startup and reset terms. No program or state equation is a rewrite.
"""
from array import array
from sys import argv
from time import process_time
K, U, X, F, G, A, B, C = range(1, 9)
NATOMS = 9
NODE_CAP = 3650000
TABLE = 1 << 22
DEPTH_CAP = 400000
COST_CAP = 1 << 60
TIME_CAP = 35


class Unknown(Exception):
    pass


def test(w):
    start = process_time()
    assert set(w) == set('LD') and w.count('L') == 1 + w.count('D')
    J = w.count('L')
    D = w.count('D')
    P = J + D
    assert all((2 * w[:k].count('L') >= k for k in range(1, P + 1)))
    lam = 1 if w.endswith('L') else 2
    u = w[:w.rindex('DD') + 2] if 'DD' in w else ''
    assert not u or u.endswith('DDD')
    assert w[len(u):] == ('L' if lam == 1 else 'L' + 'LD' * w[len(u):].count('D'))
    # The table records only application node identities, never rewrites.
    # kind: 1 K, 2 U, 3 K_, 4 U_, 5 U__, 6 inert-headed, 0 reducible.
    left = array('I', [0]) * NATOMS
    right = array('I', [0]) * NATOMS
    kind = array('B', [0, 1, 2] + [6] * 6)
    tag = (0, 3, 4, 0, 5, 0, 6)
    memo = array('I', [0]) * NATOMS
    path = array('I', [0]) * NATOMS
    ucalls = array('I', [0]) * NATOMS
    tab = array('I', [0]) * TABLE

    def ap(a, b):
        slot = (a * 2654435761 ^ b * 1597334677) & TABLE - 1
        while tab[slot]:
            p = tab[slot]
            if left[p] == a and right[p] == b:
                return p
            slot = slot + 1 & TABLE - 1
        n = len(kind)
        if n >= NODE_CAP:
            raise Unknown(('node cap', n))
        if n % 65536 == 0 and process_time() - start > TIME_CAP:
            raise Unknown(('cpu cap', n))
        tab[slot] = n
        left.append(a)
        right.append(b)
        kind.append(tag[kind[a]])
        memo.append(0)
        path.append(0)
        ucalls.append(0)
        return n

    def call(a, *xs):
        for b in xs:
            a = ap(a, b)
        return a

    def rho(a, x, word=w):
        for ch in word:
            x = ap(a, x) if ch == 'L' else ap(x, a)
        return x

    def view(t):
        args = []
        while t >= NATOMS:
            args.append(right[t])
            t = left[t]
        return (t, args[::-1])
    count = uses = done = hits = peak = 0

    def wh(t):
        # First get the left child's head result, then see whether the
        # next supplied argument makes a K or U redex. A negative frame
        # records that the contractum is currently being evaluated.
        nonlocal count, uses, done, hits, peak
        todo = array('i')
        c0 = array('Q')
        u0 = array('Q')
        while True:
            while not kind[t] and (not memo[t]):
                todo.append(t)
                c0.append(count)
                u0.append(uses)
                t = left[t]
            if len(todo) > DEPTH_CAP:
                raise Unknown(('depth', len(todo)))
            peak = max(peak, len(todo))
            if not kind[t]:
                count += path[t]
                uses += ucalls[t]
                t = memo[t]
                hits += 1
                assert kind[t]
            while todo:
                n = todo[-1]
                if n < 0:
                    n = -n
                elif kind[t] == 3 or kind[t] == 5:
                    todo[-1] = -n
                    count += 1
                    done += 1
                    if kind[t] == 3:
                        t = right[t]
                    else:
                        a, b, x = (right[left[t]], right[t], right[n])
                        t = call(b, rho(a, x), a)
                        uses += 1
                    break
                else:
                    t = ap(t, right[n])
                    assert kind[t]
                todo.pop()
                if count >= COST_CAP:
                    raise Unknown(('cost cap', count))
                if count - c0[-1] >= 1 << 32:
                    raise Unknown(('memo path cap', count - c0[-1]))
                memo[n] = t
                path[n] = count - c0.pop()
                ucalls[n] = uses - u0.pop()
            else:
                return t
    # Constructors do not evaluate their arguments.

    def pad(n, t):
        assert n >= 0
        for _ in range(n):
            t = ap(K, t)
        return t

    def chain(seq, t):
        for s in reversed(seq):
            t = call(U, s, t)
        return t

    def Bp(v):
        return call(U, K, ap(U, v))
    # Determine t using this word prefix on a separate literal name.
    name, args = view(wh(rho(U, A, u)))
    assert name == A
    t = len(args)
    count = uses = done = hits = peak = 0
    a = P + 10
    z = a + 8
    i = P - 1 - lam
    assert i >= 2 or (i == 0 and w == 'LLD')
    yp = a - 1 - 2 * lam
    hp = a - 1 - lam
    h = 1 + (z + 1) * (P + 1)
    N = J * h + D + 2
    Q = J * N + D
    W = J * (Q + 2) + D + 2
    e = W - N - 1
    pre = w.index('D') * Q
    B = Bp(pad(a - 2, K))
    V = Bp(B)
    R = call(U, V, U)
    startTerm = pad(a, K)

    def prefix(data):
        slots = {}
        for idx, num, term in data:
            assert 0 <= idx <= z and idx not in slots
            slots[idx] = pad(num, term)
        seq = []
        for idx in range(z + 1):
            v = slots.get(idx, startTerm)
            seq += [K] * (P - 1) + [Bp(v) if lam == 1 else ap(U, v)]
        assert len(seq) == (z + 1) * P
        return chain(seq, Bp(K))
    L = prefix([(0, 0, K), (1, z - 1, K), (yp, N + P - yp - 3, R), (a, Q - a - 1, U), (a + 2, Q - a - 3, U), (a + 4, W - a - 7, R), (z - 1, Q + pre - z - 3 + (P - 1), R), (z, W - z - 3, R)])
    HF = prefix([(hp, N + P - hp - 2, R), (a + 2, N + W - a - 6, R)])
    arg = pad(N - 3, K)
    g = Bp(arg)
    width = 1
    for _ in range(w[len(u):].count('D')):
        width = J * width + D + lam + width

    def H(v):
        return call(U, HF, ap(U, v))

    def Apply(f):
        return [K] * t + [U] + [K] * (Q - 2) + [H(pad(2 if lam == 1 else width, f))]
    startup = Apply(U) + Apply(ap(U, L)) + Apply(U)
    assert len(startup) == 3 * (t + Q)
    m = P + D + 2
    n = m + (e + m + len(startup)) % 2
    c = e + n
    assert J * (n - P) > D + 1 and (c + len(startup)) % 2 == 0
    stages = [g] + [K] * c + startup
    tree = chain(stages, R)
    seen = bytearray(len(kind))
    pending = [tree]
    atoms = set()
    while pending:
        v = pending.pop()
        if seen[v]:
            continue
        seen[v] = 1
        if v < NATOMS:
            atoms.add(v)
        else:
            pending.extend((left[v], right[v]))
    assert atoms == {K, U}
    del seen, pending
    print('plan', w, 'h,N,Q,W,t,e', h, N, Q, W, t, e, 'width,c,n,stages,dag', width, c, n, len(stages), len(kind), flush=True)
    # Contract on the left of the pending spine, storing every stage.
    # Reduce each literal K redex made by D under the suffix context.
    # The word has exactly one variable occurrence, so this uses one step.
    fillers = [ap(A, pad(i, F)) for i in range(n)]
    st = list(fillers)
    x = X
    while tree != R:
        assert kind[tree] == 5
        a0, tree = (right[left[tree]], right[tree])
        st.append(a0)
        count += 1
        uses += 1
        done += 1
        for ch in w:
            x = ap(a0, x) if ch == 'L' else ap(x, a0)
            if a0 == K and ch == 'D':
                assert kind[left[x]] == 3
                x = right[left[x]]
                done += 1
                count += 1
    assert st[n:] == stages
    # Normalize a few subterms *by the same literal evaluator* inside
    # the actual pending term. Reinsert after checking the observed spine.
    h1, s1 = view(wh(x))
    assert h1 == U and len(s1) == 1
    h2, s2 = view(wh(s1[0]))
    assert h2 == U and len(s2) == 2 and (s2[0] == L)
    last = wh(s2[1])
    assert kind[last] == 4
    x = ap(h1, call(h2, s2[0], last))
    print('startup done', count, len(kind), flush=True)
    state = wh(ap(tree, x))
    Z0 = x
    Z1 = ap(x, B if lam == 1 else V)
    expected = [call(U, Z1, V), call(U, Z0, V)]
    visits = {}
    for step in range(c + len(startup) + 1):
        hh, ss = view(state)
        assert hh == U and len(ss) == 2 and (ss[1] == V)
        state = call(hh, wh(ss[0]), ss[1])
        assert state == expected[step % 2], ('switch', step, state, expected[step % 2])
        if step == c + len(startup):
            break
        ctrl = st.pop()
        if ctrl in (K, U):
            letter = 'K' if ctrl == K else 'U'
        else:
            assert kind[ctrl] == 5 and right[left[ctrl]] == HF and (kind[right[ctrl]] == 4)
            letter = 'H'
        key = ('long', 'short')[step % 2] + '-' + letter
        visits[key] = visits.get(key, 0) + 1
        state = wh(ap(state, ctrl))
    print('resets done', count, len(kind), visits, flush=True)
    assert len(visits) == 6 and sum(visits.values()) == len(stages) - 1
    assert st.pop() == g and st == fillers
    term = call(state, g, *reversed(st))
    node = wh(term)
    head, stack = view(node)
    assert head == X and len(stack) == P, ('width', head, len(stack), P)
    assert stack == [arg if letter == 'L' else g for letter in w], ('slots', stack)
    print('PASS', w, 'n,P,total,U,executed,hits,depth,nodes', n, P, count, uses, done, hits, peak, len(kind), flush=True)
    tab = left = right = kind = memo = path = ucalls = None

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    for word in argv[1:] or ['LLD', 'LLDLD', 'LLLDDDL', 'LDLLLDDDL']:
        try:
            test(word)
        except Unknown as ex:
            print('UNKNOWN', word, ex, flush=True)
