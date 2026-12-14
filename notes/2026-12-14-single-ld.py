"""Literal one-leading controls at r>=2, d>=1, terminal isolated D.

Use the same K selector as at terminal L. Every pair led by U
is U,U. In particular slot M is available also when M=3.
Use the C068 shifts and separate the odd run for each stage from
the even padding run. Choose the same list size bound as in Lean.
Residual lists retain three distinct extra inputs in addition.
"""

K, U, X, Z = "KUXZ"


def pad(n, x):
    assert n >= 0
    for _ in range(n):
        x = K, x
    return x


def W(a, b):
    return (U, a), (K, b)


def chain(seq, receiver):
    for a in reversed(seq):
        receiver = W(a, receiver)
    return receiver


def word(w, a, x):
    for c in w:
        x = (a, x) if c == "L" else (x, a)
    return x


def case(w, r, full=False, cap=1_800_000, full_cap=12_000_000):
    J, D = w.count("L"), w.count("D")
    d, M, B = J-D, r+1, 2*r+1
    C = J*M+D
    h0 = C+B
    assert set(w) == {"L", "D"} and w.endswith("LD") and d > 0 and r >= 2
    assert all(2*w[:i].count("L") >= i for i in range(len(w)+1))
    end = w.rfind("DD")+2 if "DD" in w else 0
    layers = w[end:].replace("LD", "B").replace("L", "A")
    assert layers.startswith("A") and layers.endswith("B") and "D" not in layers

    def rho(a, x):
        return word(w, a, x)

    def test(label, p, args, q, n, fuel=cap):
        args = list(args[::-1])
        calls = 0
        for j in range(fuel+1):
            while type(p) is tuple:
                p, y = p
                args.append(y)
            if p == K and len(args) >= 2:
                p = args.pop()
                args.pop()
            elif p == U and len(args) >= 3:
                a, p, v = args.pop(), args.pop(), args.pop()
                args.extend([a]*r)
                args.append(rho(a, v))
                args.append(a)
                calls += 1
            else:
                assert p == q and (n is None or len(args) == n), (label, p, len(args), q, n, j)
                return args[::-1], j, calls
        raise RuntimeError(("UNKNOWN", label, w, r, fuel))

    t = len(test("prefix", word(w[:end], U, X), [], X, None)[0])
    widths = []
    for f in layers:
        if f == "A":
            widths.append(None)
        else:
            widths.append((C if widths[-1] is None else J*widths[-1]+D)+B)
    markers = {z for z in widths if z is not None}
    G = sum(M-2+(f == "B") for f in layers[1:])
    small = C+t+G-2+r
    ends = K, pad(M, (U, K))

    def boost(p):
        for z in widths[1:]:
            p = pad(M if z is None else z-1, (U, p))
        return U, p

    boosts = [boost(p) for p in ends]
    for j, op in enumerate(boosts):
        test("shift", rho(op, rho(U, X)), [], X, small+j)

    def correction(q, count, parity=None):
        modulus = d if parity is None else 2*d
        residue = 0 if parity is None else parity*d
        larger = (residue-q-count*small) % modulus
        b = (q+count*small+larger)//d
        assert larger <= count and b*d == q+count*small+larger
        assert parity is None or (b >= 1 and b % 2 == parity)
        seq = [K]*b
        for i in range(count):
            seq.extend([U, boosts[int(i < larger)]])
        return seq

    def correct(q, odd=1):
        return correction(q, 2*d-1, odd)

    cut = correction(C-1, d-1)
    bound = M+1
    for _ in range(D):
        bound = J*bound+D+B
    assert bound >= max(markers)
    u = bound+2*M+6
    h = h0+u*(1+r*(1+len(cut)))
    N = J*h+D+C+3*r+1
    i = N+u-1
    t0 = J*N+D+B

    def lam(n):
        return n-i-2

    c = U, pad(i+2*M-3, K)
    alpha = pad(lam(t0+M-2), U)
    p = pad(lam(2*N-1)+r-1, U)
    pos = {1: c, 2: c, u-M: alpha, u-M+1: alpha, u: p}

    # Share only syntax. Each evaluator step consumes one K or U.
    copies = [U]
    for _ in range(N+3*M):
        copies.append((K, copies[-1]))

    def shape(j):
        return j == M+1 or (j >= C+B and (j-D-B) % J == 0)

    for j in range(3, u):
        if j not in pos:
            pos[j] = copies[N-j+2*M-3] if shape(j+1) else copies[N-j+3*M-2]
    for width in markers | {M+1}:
        assert pos[width-1] is copies[N-width+2*M-2]
        assert pos[width] is copies[N-width+3*M-2]
    L = W((U, K), (U, K))
    for j in range(u, 0, -1):
        L = chain(cut, W((U, pos.get(j, K)), L))
    ls, _, _ = test("fixed appender", L, [X], X, h)
    assert all(ls[j-1] is val for j, val in pos.items())

    def macro(last):
        rows = [(t, U)]
        for j in range(len(layers)-1, 0, -1):
            width = widths[j]
            if width is None:
                q, b = C-2, M
            else:
                q, b = C-1, width-1
            v = pad(b, (U, L)) if last and j == 1 else pad(b-1, K)
            rows.append((q, (U, v)))
        return rows

    def seqof(rows):
        return [v for q, op in rows for v in correct(q, 0)+[op]+correct(0)]

    def transform(seq, x):
        for a in seq:
            x = rho(a, x)
        return x

    st = test("First", transform(seqof(macro(False)), X), [], U, 1)[0]
    test("First payload", st[0], [], X, 0)
    l, y = test("Last", transform(seqof(macro(True)), X), [], U, 2)[0]
    assert l is L
    st = test("Last operand", y, [], U, 1)[0]
    test("Last payload", st[0], [], X, 0)
    g = U, pad(N-3*r-1, K)
    a = C+7*r+3
    n = a+2-6*r
    assert J*(n-C) > D+r
    seq = ([g]+correct(a, 0)+seqof(macro(False))+correct(h+2*M-2, 0)
           +seqof(macro(False))+seqof(macro(True)))
    T = transform(seq, X)
    F = U, T
    ls, _, _ = test("station", T, [Z], Z, N)
    assert all(ls[j-1] is val for j, val in pos.items())
    costs = {}
    for op, z in [(K, Z), (U, U)]+[(o, Z) for o in seq[1:] if o not in (K, U)]:
        if id(op) in costs:
            continue
        ss, cost, calls = test("return", F, [op, z], U, 1)
        assert ss[0] is T
        costs[id(op)] = cost, calls
    st = [q for q in reversed(seq[1:]) for _ in range(r)]
    assert len(st) % 2 == 0
    tt, uu, pairs = 2*len(seq), len(seq), 0
    for op, z in zip(st[::2], st[1::2]):
        if op == U:
            assert z == U
            pairs += 1
        co, us = costs[id(op)]
        tt += co
        uu += us
    surplus = ["tail-a", "tail-b", "tail-c"]
    ext = [str(j) for j in range(n)]+surplus
    ss, co, us = test("exit", F, [g]*r+ext, X, C+3)
    assert ss[-3:] == surplus
    tt += co
    uu += us
    if full:
        ss, co, us = test("entire chain", chain(seq, U), [X]+ext, X, C+3, full_cap)
        assert ss[-3:] == surplus and tt == co and uu == us
    print(w, r, d, layers, t, h, N, len(seq), pairs, n, C,
          "full" if full else "composed", tt, uu, flush=True)


if __name__ == "__main__":
    print("word r d layers t h N stages UU-pairs inputs residual mode steps U-steps (three further inputs retained)")
    case("LLD", 2, full=True)
    for w, r in [("LLD", 3), ("LLLD", 2), ("LLLD", 3), ("LLDLLD", 2), ("LLDLD", 2), ("LLDDLLD", 2)]:
        case(w, r)
