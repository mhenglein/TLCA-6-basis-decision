"""Selected grouped K,U controls for the inner mixed table.
An exact neutral-argument head path of C is replayed by substitution.
A pending chunk stores a suffix of its actual operand list. No
other appender, state equation, Q law or table result is a rewrite.
"""
from time import process_time
K, U, X, F, Z = range(1, 6)
if not __debug__:
    raise RuntimeError('enable assertions')
N = 11
# Unshared literal terms are huge. Keep a compact, deterministic slot plan.

def slots():
    used = set(range(N + 3))
    ns, pairs = ([], {})
    for q in range(N + 1):
        n = 30
        while True:
            chosen = {n + 1, n + q + 3, n + q - 11}
            if q == 0:
                chosen.add(n - 6)
            if q == 2:
                chosen.add(n - 14)
            if not used & chosen:
                break
            n += 1
        ns.append(n)
        used.update(chosen)
    ns.extend([30, 30])
    first = max(used) + 1
    for q in range(N + 1):
        for b in range(q, N + 1):
            s = first
            while s in used or s + q + 1 in used:
                s += 1
            pairs[q, b] = s
            used.update([s, s + q + 1])
    return (ns, pairs, max(used) + 1)
ns, pairs, p = slots()
print('selectors', ns, 'initial test', pairs[0, 0])
k = 2 * p + 1
width = lambda b: (k + 1) * (1 << b) - 1
print('p,k,last width', p, k, width(N), flush=True)
# Positive children are nodes. A negative left field represents
# that many literal K applications around the right field.
nodes = [(0, 0)] * 6
ids = {}
contains = [False] * 5 + [True]

def node(a, b):
    if (a, b) in ids:
        return ids[a, b]
    assert len(nodes) < 600000, 'node cap'
    n = ids[a, b] = len(nodes)
    nodes.append((a, b))
    contains.append(a > 0 and contains[a] or contains[b])
    return n

def pad(n, t):
    assert n >= 0
    if not n:
        return t
    a, b = nodes[t]
    return node(a - n, b) if a < 0 else node(-n, t)

def ap(t, *args):
    for x in args:
        t = pad(1, x) if t == K else node(t, x)
    return t

def Q(x):
    return ap(x, x, ap(x, ap(x, x)))

def w(f):
    return ap(U, pad(1, f))

def W(f, g):
    return ap(w(f), g)

def A(c):
    return W(w(pad(1, c)), w(pad(1, K)))
H = W(K, U)
G = ap(U, K, K)
V = [None] * p

def setV(i, v):
    assert 0 <= i < p and V[i] is None, (i, V[i], v)
    V[i] = v
for q, n in enumerate(ns):
    v = A(pad(n + 13, K))
    for _ in range(2):
        v = W(v, w(pad(1, K)))
    setV(q, v)
i = ns[0] - 6
setV(i, pad(k - i - 2, K))
i = ns[2] - 14
setV(i, pad(k - i - 4, U))
for q in range(N + 1):
    n = ns[q]
    i = n + q + 3
    setV(i, pad(k - i + q - 1, K))
    i = n + q - 11
    setV(i, pad(k - i - 3, K))
    j = slot = n + 1
    for b in range(q, N + 1):
        s = pairs[q, b]
        i = width(b) + s
        setV(slot, pad(i - j - 2, K))
        setV(s + q + 1, pad(k - s - 4, H) if q == b else pad(k - q - s - 4, K))
        j = i
        slot = s
V = [v or K for v in V]
C = W(w(pad(1, V[-2])), w(pad(1, V[-1])))
for v in reversed(V[:-2]):
    C = W(w(pad(1, v)), C)
h = pad(7, X)
y = pad(2, ap(U, h))
M = ap(U, ap(U, h), U)
t = W(C, ap(U, y))
S = [t]
for _ in range(N + 1):
    S.append(W(S[-1], S[-1]))
# Interpret applications literally, sharing the C Z path only.

def subst(x, z):
    if not contains[x]:
        return x
    if x == Z:
        return z
    a, b = nodes[x]
    if a < 0:
        return pad(-a, subst(b, z))
    return ap(subst(a, z), subst(b, z))
tmpl = []
tc = 0
seen = 0
count = 0
timer = process_time()

def head(x, *args):
    global seen, count
    stack = list(reversed(args))
    size = len(args)

    def pop():
        nonlocal size
        size -= 1
        a = stack.pop()
        if type(a) == int:
            return a
        i, z = a
        if i + 1 < len(tmpl):
            stack.append((i + 1, z))
        assert i < p, ('entered unprogrammed', i, z)
        return subst(tmpl[i], z)

    def drop(n):
        nonlocal size
        size -= n
        while n:
            a = stack.pop()
            if type(a) == int:
                n -= 1
            else:
                i, z = a
                if n < len(tmpl) - i:
                    stack.append((i + n, z))
                    return
                n -= len(tmpl) - i
    while True:
        seen += 1
        if seen % 65536 == 0:
            assert seen < 15000000 and process_time() - timer < 25, ('step/cpu cap', seen)
        a, b = nodes[x]
        if x == C and tmpl and size:
            x = pop()
            stack.append((0, x))
            size += len(tmpl)
            count += tc
        elif a > 0:
            stack.append(b)
            size += 1
            x = a
        elif a < 0:
            n = min(-a, size)
            drop(n)
            count += n
            if n < -a:
                return (pad(-a - n, b), [])
            x = b
        elif x == K and size >= 2:
            x = pop()
            drop(1)
            count += 1
        elif x == U and size >= 3:
            f = pop()
            x = pop()
            v = pop()
            stack.extend([v, ap(f, Q(v), v)])
            size += 2
            count += 1
        else:
            assert size < 10000, ('large final', x, size)
            return (x, [pop() for _ in range(size)])

def expose(x):
    h, s = head(x)
    return ap(h, *s)
hd, tmp = head(C, Z)
assert hd == Z and len(tmp) == k - 2
tc = count
print('C actual path', tc, len(tmp), len(nodes), flush=True)

def check(x, ex):
    global count
    count = 0
    # Reduce while reading back the head, including any exact
    # literal K prefixes. Only reduce below a mismatching child.
    todo = [(x, ex)]
    while todo:
        a, b = todo.pop()
        if a == b:
            continue
        u = expose(a)
        if u == b:
            continue
        j, r = nodes[u]
        l, s = nodes[b]
        if j < 0 and l < 0:
            n = min(-j, -l)
            todo.append((pad(-j - n, r), pad(-l - n, s)))
        elif j > 0 and l > 0:
            todo.extend([(j, l), (r, s)])
        else:
            raise AssertionError(('different', u, b, nodes[u], nodes[b], count))
    return count
# All first p operands can be reduced under the neutral head C Z.
# Check these before enabling the shortcut.
for v, d in zip(tmp[:p], V, strict=True):
    tc += check(v, d)
tmpl = V + tmp[p:]
print('C prefix checked', tc, len(tmpl), len(nodes), flush=True)
# Exact reduction certificates (a,b,cost) between two hash-consed
# literal trees. Allow transitivity and application congruence.

def lit(a, b):
    n = check(a, b)
    return (a, b, n)

def chain(*args):
    x, y, n = args[0]
    for l, r, m in args[1:]:
        assert y == l, (y, l)
        y = r
        n += m
    return (x, y, n)

def lift(r, *args):
    x, y, n = (r, r, 0) if type(r) == int else r
    for a in args:
        l, h, m = (a, a, 0) if type(a) == int else a
        x = ap(x, l)
        y = ap(y, h)
        n += m
    return (x, y, n)

def fireK(x, v):
    return (ap(K, x, v), x, 1)

def fireU(f, g, x):
    return (ap(U, f, g, x), ap(g, ap(f, Q(x), x), x), 1)

def fireW(f, g, x):
    return chain(fireU(pad(1, f), g, x), lift(g, lift(fireK(f, Q(x)), x), x))

def fireG(x):
    return chain(fireU(K, K, x), fireK(ap(K, Q(x), x), x), fireK(Q(x), x))

def fireAppender(z, x, v):
    return chain(fireU(pad(2, z), x, v), lift(x, chain(lift(fireK(pad(1, z), Q(v)), v), fireK(z, v)), v))

def fireA(z, x):
    B = w(pad(1, z))
    return chain(fireW(B, w(pad(1, K)), x), fireAppender(K, ap(B, x), x), lift(fireAppender(z, x, K), x))
T = {}

def action(a, q, b):
    c = S[b] if b >= 0 else K if b == -1 else M
    assert a + q <= (b if b >= 0 else N)
    inp = pad(q, c)
    ex = pad(q + 1, c) if a + q != b else pad(q - 1, H) if q else S[b + 1]
    if (a, q, b) not in T:
        if not a:
            r = lit(ap(t, inp), ex)
        else:
            s = S[a - 1]
            u = action(a - 1, q, b)
            v = action(a - 1, q + 1, b)
            l = chain(fireW(s, s, inp), lift(s, u, inp), lift(v, inp))
            if a + q == b and (not q):
                r = chain(l, fireW(K, U, S[b]))
            else:
                r = chain(l, fireK(ex, inp))
        assert r[:2] == (ap(S[a], inp), ex)
        T[a, q, b] = r
    return T[a, q, b]

def trigger(a, b):
    c, d = (H, K) if b == -1 else (U, M)
    if not a:
        r = lit(ap(t, c), d)
    else:
        s = S[a - 1]
        r = chain(fireW(s, s, c), lift(s, trigger(a - 1, b), c), lift(action(a - 1, 0, b), c), fireK(d, c))
    assert r[:2] == (ap(S[a], c), d)
    return r

def change(a):
    b = a + 1
    s, t1 = (S[a], S[b])
    sq = action(a, 0, a)
    r = chain(lift(sq, lift(s, sq)), lift(t1, action(a, 0, b)), fireW(s, s, pad(1, t1)), lift(s, action(a, 1, b), pad(1, t1)), lift(trigger(a, -1), pad(1, t1)))
    assert r[:2] == (Q(s), pad(2, t1))
    return r

def load(P, x, a, v, first=False):
    f = U if first else stages[a - 1]
    o = ap(f, x)
    r = chain(fireW(f, W(P, G), x), lift(fireW(P, G, o), x), lift(G, v, o, x), lift(fireG(S[a]), o, x), lift(change(a), o, x), lift(fireK(pad(1, S[a + 1]), o), x), fireK(S[a + 1], x))
    p = W(f, W(P, G))
    assert r[:2] == (ap(p, x), S[a + 1])
    return (p, r)

def leaves(d):
    old = [d]
    found = set()
    while old:
        z = old.pop()
        if z in found:
            continue
        found.add(z)
        a, b = nodes[z]
        if a:
            old.extend([a if a > 0 else K, b])
    return found & {K, U, X, F, Z}

def size(d):
    # Node IDs are assigned after both children.
    cost = [0] * len(nodes)
    for i in range(1, d + 1):
        a, b = nodes[i]
        cost[i] = 1 if not a else (cost[a] if a > 0 else -a) + cost[b]
    return cost[d]
stages = [K, K, U] + [K] * 7
if __name__ == '__main__':
    for b in range(-2, N + 1):
        for q in range(N + 1 if b < 0 else b + 1):
            action(0, q, b)
    for b in [-1, -2]:
        trigger(0, b)
    print('base actions', len(T) + 2, seen, len(nodes), flush=True)
    inp = [X]
    for f in reversed(stages):
        inp.append(ap(f, inp[-1]))
    inp.reverse()
    assert inp[0] == y
    P, r = load(w(C), y, 0, (t, t, 0), True)
    for a, x in enumerate(inp[1:], 1):
        P, r = load(P, x, a, r)
    print('loaded', r[2], len(T), seen, len(nodes), flush=True)
    D = W(P, A(U))
    s = S[N]
    assert leaves(D) == {K, U}
    z = chain(fireW(P, A(U), X), lift(A(U), r, X), lift(fireA(U, s), X), lift(trigger(N, -2), K, s, X), lit(ap(M, K, s, X), pad(2, X)))
    assert z[:2] == (ap(D, X), pad(2, X))
    print('complete', size(D), 'literal leaves', z[2], 'grouped reductions via congruence', seen, len(nodes), flush=True)
