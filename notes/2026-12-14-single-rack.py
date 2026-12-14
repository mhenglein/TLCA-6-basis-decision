"""Literal K,U controls for one leading copy, terminal L, r>=2.

C counts JM+D. The direct checks include the two consecutive shifts,
the exact correction, the tail selector, both alpha slots, all returns
and an exit on distinct operands with three extra operands retained.
Composed costs add separately executed returns and exits to the two
head steps per W. Each full case also executes the entire closed chain.
A fuel exception is inconclusive.
"""

K, U, X, Z = "KUXZ"


def pad(n, p):
    assert n >= 0
    for _ in range(n):
        p = K, p
    return p


def W(a, b):
    return (U, a), (K, b)


def chain(operators, receiver):
    for a in reversed(operators):
        receiver = W(a, receiver)
    return receiver


def word(w, a, x):
    for letter in w:
        x = (a, x) if letter == "L" else (x, a)
    return x


def case(w, r, full=False, cap=350_000, full_cap=5_000_000, details=False):
    assert set(w) == set("LD") and w.endswith("L") and r >= 2
    J, D = w.count("L"), w.count("D")
    d = J-D
    M, B = r+1, 2*r+1
    C = J*M+D
    assert d > 0 and all(2*w[:i].count("L") >= i for i in range(len(w)+1))
    start = w.rfind("DD")+2 if "DD" in w else 0
    layers = w[start:].replace("LD", "B").replace("L", "A")
    assert layers.startswith("A") and layers.endswith("A") and "D" not in layers

    def rho(a, x):
        return word(w, a, x)

    # With a bare atom at the head, these are the only two rules.
    def head(label, term, args, fuel=cap):
        stack = list(reversed(args))
        calls = 0
        for n in range(fuel+1):
            while type(term) is tuple:
                term, arg = term
                stack.append(arg)
            if term == K and len(stack) >= 2:
                term = stack.pop()
                stack.pop()
            elif term == U and len(stack) >= 3:
                a, term, x = stack.pop(), stack.pop(), stack.pop()
                stack.extend([a]*r)
                stack.append(rho(a, x))
                stack.append(a)
                calls += 1
            else:
                return term, stack[::-1], n, calls
        raise RuntimeError(("UNKNOWN", w, r, label, fuel))

    def check(label, p, args, target, size):
        last, rest, steps, uc = head(label, p, args)
        assert last == target and len(rest) == size, (label, last, len(rest), steps, uc)
        return rest

    H = word(w[:start], U, X)
    last, st, _, _ = head("stripped prefix", H, [])
    assert last == X
    t = len(st)
    marks = []
    length = None
    g = 0
    prev = H
    for j, layer in enumerate(layers):
        if j:
            g += M-1-int(layer == "A")
        if layer == "A":
            length = None
            marks.append(M)
            prev = U, prev
        else:
            length = (C if length is None else J*length+D)+B
            marks.append(length-1)
            block = (U, prev), U
            slots = check("B selector", block, [Z], Z, length)
            assert slots[-1] is prev
            prev = block

    def lift(p, stop=len(layers)):
        for b in marks[1:stop]:
            p = pad(b, (U, p))
        return p

    single = len(layers) == 1
    R = K if single else lift(pad(M, K), len(layers)-1)
    e = t+B+3*M-2 if single else t+B+2*M-3+g
    check("penultimate value", prev[1], [R]+[Z]*(B+3*M-3), X, e)

    delta = C+g-2+t
    small = delta+r
    h0 = C+B
    seed = W((U, K), (U, K))
    check("seed", seed, [X], X, h0)
    shifts = (lift(K), lift(pad(M, (U, K))))

    def boost(A, count, large):
        assert 0 <= large <= count
        for j in range(count):
            A = W(U, W((U, shifts[int(j < large)]), A))
        return A

    for j in (0, 1):
        st = check("shift", boost(seed, 1, j), [X, Z], X, h0+small+j+2*r+1)
        assert st[-1] == Z

    def cut_data(f):
        large = (-f-(d-1)*small) % d
        erasures = (f+(d-1)*small+large)//d
        assert d*erasures == f+(d-1)*small+large
        return erasures, large

    def cut(A, f):
        erasures, large = cut_data(f)
        return chain([K]*erasures, boost(A, d-1, large))

    def cut_tail(f):
        return r*(2*(d-1)+cut_data(f)[0])

    n0 = C-r
    base = h0+(2*d-1)*(small+2*r)
    large = (d-n0-delta-base) % (2*d)
    E = boost(seed, 2*d-1, large)
    s = base+large
    b = (n0+delta+s)//d
    assert b > 0 and b % 2 and d*b == n0+delta+s
    check("length s", E, [X], X, s)
    P = lift(pad(M, E))
    Q = P
    for _ in range(M):
        assert Q[0] == K
        Q = Q[1]
    ell = s if single else M
    assert (Q is E) if single else (Q[0] == U)
    st = check("Q on a trigger", Q, [X, Z], X, 1+ell)
    if single:
        assert st[-1] == Z
    check("phase", rho((U, P), rho(U, X)), [Z], X, 1+delta+s)
    corr = U, Z
    for _ in range(b):
        corr = rho(K, corr)
    corr = rho((U, P), rho(U, corr))
    assert check("exact correction", corr, [Z]*n0, U, 1) == [Z]

    u = 2*M+6
    count = u+B+2
    h = h0+count*(1+r+cut_tail(C-1))-1+cut_tail(1)
    N = J*h+D+B
    i, t0 = N+u-1, J*N+D+B

    def lam(n):
        return n-i-2

    c = U, pad(i+2*M-3, K)
    e0 = pad(t0+M-4, U)
    y = pad(N+M-3+ell, U)
    alpha = pad(lam(t0+M-2), U)
    p = pad(lam(2*N-1)+r-1, U)
    v = pad(lam(h+N+2*M-2), U)
    slots = {1: c, 2: c, 3: e0, M+1: y, u-M: alpha, u-M+1: alpha, u: p, u+B: v}
    assert len(slots) == 8 and h >= count
    prefix = [slots.get(j, K) for j in range(1, count+1)]
    L = seed
    for val in reversed(prefix):
        L = cut(W((U, val), L), C-1)
    L = cut(L, 1)
    ls = check("appender L", L, [Z], Z, h)
    assert all(a is b0 for a, b0 in zip(ls, prefix))

    # Allow a larger odd a and verify the same gain with no extra assumptions.
    a = 1
    while J*(a*d+3-e-r-C-1) <= D+r:
        a += 2
    a += 2
    n = a*d+3-e-r
    assert n >= 1 and e+r+n-2 == a*d+1 and J*(n-C-1) > D+r
    g0 = U, pad(N-B, (U, R))
    phase, V = (U, P), (U, L)
    operators = [g0]+[K]*a+[U]+[K]*b+[U, phase, V]
    T = X
    for op in operators:
        T = rho(op, T)
    F = U, T
    st = check("state list", T, [Z], Z, N)
    assert all(a0 is b0 for a0, b0 in zip(st, prefix))
    assert st[N-h+u-1] is v
    # At F U U the original fourth and later slots follow M+1 new ones.
    su = check("F U z", F, [U, Z], Z, t0)
    offset = N+int(w[1] == "D")
    assert all(su[offset+j-1] is a0 for j, a0 in slots.items())
    alpha_index = i-(M+1)-offset+3
    assert alpha_index == u-M+1-int(w[1] == "D")
    assert su[offset+alpha_index-1] is alpha

    resets = {}
    labels = []
    for label, first, second in (("V", V, Z), ("UP", phase, Z), ("K", K, Z),
                                 ("UU", U, U), ("UK", U, K)):
        last, rest, steps, uc = head(label, F, [first, second])
        assert last == U and len(rest) == 1 and rest[0] is T, (label, last, len(rest))
        key = (id(first), second if first == U else None)
        resets[key] = steps, uc
        labels.append((label, steps))
    stack = [f for f in reversed(operators[1:]) for _ in range(r)]
    assert len(stack) % 2 == 0
    steps, uc = 2*len(operators), len(operators)
    for left, right in zip(stack[::2], stack[1::2]):
        assert left != U or right in (U, K)
        cost, calls = resets[id(left), right if left == U else None]
        steps += cost
        uc += calls
    extras = ["tail-a", "tail-b", "tail-c"]
    args = [f"v{j}" for j in range(n)]+extras
    last, rest, cost, calls = head("exit", F, [g0]*r+args)
    assert last == X and len(rest) == C+1+len(extras) and rest[-3:] == extras
    labels.append(("exit", cost))
    steps += cost
    uc += calls
    if full:
        closed = chain(operators, U)
        last, rest, actual, calls = head("entire chain", closed, [X]+args, full_cap)
        assert last == X and len(rest) == C+1+len(extras) and rest[-3:] == extras
        assert (actual, calls) == (steps, uc), ((actual, calls), (steps, uc))
    mode = "full" if full else "composed"
    print(w, r, d, layers, t, g, s, ell, e, alpha_index, a, b, h, N, n, C+1,
          mode, steps, uc, flush=True)
    if details:
        print(" ".join(f"{label}={cost}" for label, cost in labels), flush=True)


if __name__ == "__main__":
    print("word r d layers t g s ell e alpha a b h N n residual mode steps U-steps (three further operands retained)")
    for w, r in (("LLDDL", 2), ("LDLLDDL", 2), ("LLDDLL", 2), ("LLDL", 2),
                 ("LLDLDL", 2), ("LLDDLLDL", 2), ("LDLLDDLL", 3)):
        case(w, r, full=(w in {"LLDDL", "LDLLDDL", "LLDL", "LLDLDL"}),
             full_cap=5_000_000, details=True)
