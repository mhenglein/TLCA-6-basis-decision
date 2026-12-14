"""Literal K,U checks for the two-state m=r=d=1 construction.

Terms are nested applications with pointer sharing. No macro reduction
rules and no compressed K erasures. A head count is the number of
saturated primitive K or U contractions. The optional memo evaluator
can force a selected operand early by congruence. It reuses only
identical redexes, comparing partial U terms under their actual last
binder in the L-ending case. Memo charges count the executed K and U
contractions including these comparisons and excluding cache hits.
Every fixed appender is a literal closed K,U tree. A per-check or
full-chain cap gives UNKNOWN. Failed assertions indicate discrepancies.
"""

if not __debug__:
    raise RuntimeError("run with assertions enabled")

K, U, X, F = "KUXF"


class Unknown(Exception):
    pass


def ap(f, *args):
    for arg in args:
        f = f, arg
    return f


def same(t, v):
    """Exact tree equality, using object identity only as a fast path."""
    todo = [(t, v)]
    while todo:
        a, b = todo.pop()
        if a is b:
            continue
        if type(a) is tuple and type(b) is tuple:
            todo.append((a[0], b[0]))
            todo.append((a[1], b[1]))
        elif a != b:
            return False
    return True


def same_list(s, t):
    return len(s) == len(t) and all(same(a, b) for a, b in zip(s, t))


def W(a, b):
    return (U, a), (K, b)


def H(a, b):
    return W((U, a), (U, b))


def chain(coeffs, receiver):
    for a in reversed(coeffs):
        receiver = W(a, receiver)
    return receiver


def form(w, a, x):
    for letter in w:
        x = (a, x) if letter == "L" else (x, a)
    return x


class Machine:
    def __init__(self, w, fuel):
        self.w = w
        self.fuel = fuel
        self.steps = self.u = self.hits = 0
        self.operands = {}
        self.redexes = {}
        self.closures = []
        self.bound = object()
        self.under = 0

    def wh(self, x, args=(), share=None, bind=False):
        stack = list(reversed(args))
        while True:
            while type(x) is tuple:
                x, v = x
                stack.append(v)
            if x == K and len(stack) >= 2:
                x = stack.pop()
                stack.pop()
            elif x == U and len(stack) >= 3:
                a, b, y = stack.pop(), stack.pop(), stack.pop()
                if b is share:
                    # Evaluate 'a' in the subterm U a b y, then that whole
                    # subterm without the external stack. Memo keys keep
                    # strong references to all nodes used by id.
                    if id(a) in self.operands:
                        _, tag, sa = self.operands[id(a)]
                        self.hits += 1
                    else:
                        tag, sa = self.wh(a)
                        if bind and tag == U and len(sa) == 2:
                            # U with two operands unfolds to one actual binder.
                            # Compare literal bodies reduced with a fresh name.
                            # No cache hit on partial terms of any other shape.
                            top, body = self.wh(U, [*sa, self.bound])
                            self.under += 1
                            for oldtop, oldbody, oldsa in self.closures:
                                if top is oldtop and same_list(body, oldbody):
                                    sa = oldsa
                                    break
                            else:
                                if len(self.closures) < 8:
                                    self.closures.append((top, body, sa))
                        if len(self.operands) < 64:
                            self.operands[id(a)] = (a, tag, sa)
                    key = id(tag), tuple(map(id, sa)), id(b), id(y)
                    if key in self.redexes:
                        _, x, extra = self.redexes[key]
                        self.hits += 1
                    else:
                        x, extra = self.wh(U, [ap(tag, *sa), b, y])
                        if len(self.redexes) < 64:
                            self.redexes[key] = ((tag, sa, b, y), x, extra)
                    stack.extend(reversed(extra))
                    continue
                x = b
                stack.extend([a, form(self.w, a, y), a])
                self.u += 1
            else:
                return x, stack[::-1]
            self.steps += 1
            if self.steps > self.fuel:
                raise Unknown(("fuel", self.fuel, self.steps, self.u, self.hits))


def case(w, full=False, cap=2_000_000, full_cap=14_000_000,
         sample=False):
    J, D = w.count("L"), w.count("D")
    C, s = 2*J+D, 2*J+D+3
    assert set(w) == {"L", "D"} and J == D+1
    assert all(2*w[:i].count("L") >= i for i in range(len(w)+1))
    strip = w.rfind("DD")+2 if "DD" in w else 0
    tau = int(w[-1] == "D")
    assert w[strip:] == ("LLD"+"LD"*(w[strip:].count("D")-1) if tau else "L")
    checks = []

    def head(label, term, args, target, n=None):
        m = Machine(w, cap)
        try:
            tag, rest = m.wh(term, args)
        except Unknown as exc:
            raise Unknown((w, label, exc.args)) from None
        assert tag == target and (n is None or len(rest) == n), (w, label, tag, len(rest))
        checks.append((label, m.steps, m.u))
        return rest

    def rho(a, x):
        return form(w, a, x)

    # Reuse the same prefixes of the two most frequent literal K towers.
    towers = {K: [K], U: [U]}

    def pad(n, x):
        assert n >= 0
        if x is K or x is U:
            row = towers[x]
            while len(row) <= n:
                row.append((K, row[-1]))
            return row[n]
        for _ in range(n):
            x = K, x
        return x

    def fixed(prefix, label):
        f = H(K, K)
        for v in reversed(prefix):
            f = chain([K]*(C-1), W((U, v), f))
        if not tau:
            f = W(K, f)
        ls = head(label, f, [X], X, s+len(prefix)*(C+1))
        assert same_list(ls[:len(prefix)], prefix)
        return f

    t = len(head("stripped", form(w[:strip], U, X), [], X))
    q, j, b = 20, 30, 60
    z = b+s+10
    h, a = s+70*(C+1), s+55*(C+1)
    P = J*h+D
    k = C+P+z-3
    # The extra high entries are used only in the short state at
    # terminal D. Omit those unused entries at terminal L in this check.
    lp = k+3 if tau else 70
    hp = s+lp*(C+1)
    n = J*hp+D+3
    Q = J*n+D
    w0 = Q+a
    if tau:
        n0 = w0+1
        t0 = J*n0+D+P+4
        t1 = C+P+w0+3
    else:
        n0, n1 = P+3, P+w0+2
        t0 = (J+1)*n0+D+1
        t1 = (J+1)*n1+D+1

    A = fixed([K]*49+[pad(a-51, U)]+[K]*5, "A")
    left = [K]*71
    right = [K]*(lp+1)
    left[1] = U, pad(q-1, K)
    right[1] = U, pad(j-1, K)
    left[2] = right[2] = pad(b-1, K)
    left[q-2] = left[q] = pad(h+P-q+2, U)
    right[q-2] = pad(n+h-q, A)
    left[j-2] = pad(n+h-j+2, U)
    left[j] = pad(h+w0-j, U)
    right[b+3] = pad(w0-n-b-5, U)
    v = Q-n+48
    right[4] = pad(v-1, K)
    right[50] = right[51] = pad(w0-v-3, U)
    left[q+3] = pad(b-q-5, K)
    right[j+3] = pad(b-j-5, K)

    def f0(m):
        return pad(m-2, H(pad(14, K), K))

    def f1(m):
        return pad(m-3, (U, pad(11, K)))

    left[b] = pad(P+20-b-2, K)
    left[16] = left[17] = f0(t0-P-21)
    right[20] = f1(t1-P-21)
    right[b] = f0(t0-b-1)
    right[j-2] = pad(2*n-j, pad(k-1, K))
    right[j] = pad(n+Q-j, f1(t1))
    if tau:
        assert b+3 < b+s < z < k-1 < lp
        right[b+s] = f1(n+t1-b-3)
        right[z] = f1(t1-C-P-z-1)
        right[k] = right[k-1] = pad(Q-n-k-1, f1(t1))
    L = fixed(left[1:], "L")
    V = U, L
    R = W(V, U)
    right[12] = pad(n-11, R)
    right[15] = pad(n+s-17, R)
    Lp = fixed(right[1:], "L'")
    p = pad(b+s-1, K)
    g = H(pad(n-3, K) if tau else pad(t1+s-3, (U, pad(n-3, K))), K)
    exit_cost = s+t1-1 if tau else 4
    final = J*s+D

    def first():
        ops = [K]*t+[U]
        widths = []
        for _ in range(w[strip:].count("D")):
            widths.append(s if not widths else J*widths[-1]+D+3)
        for width in reversed(widths):
            ops += [K]*(final-2)+[H(p, pad(width-1, K))]
        return ops

    def apply(f):
        if tau:
            return first()+[K]*(final-2)+[H(p, pad(2, f))]
        ops = first()
        for v in (pad(2, f), K):
            ops += [K]*(final-1)+[H(p, v)]
        return ops

    ops = first()+[K]+apply((U, Lp))+first()
    if not tau:
        ops += apply((U, L))
    c = exit_cost+final+3
    if (len(ops)+c) % 2 == 0:
        c += 1
    count = c-exit_cost
    assert J*(count-final) > D+1
    program = [g]+[K]*c+ops
    payload = pad(c, rho(g, X))
    Y = W(Lp, (U, payload))
    zs = (ap(U, Y, L), (U, Y)) if tau else (W(L, (U, Y)), ap(U, L, (U, Y)))
    head("Y", Y, [F], F, n)
    for ix, zi in enumerate(zs):
        znext = rho(V, zi)
        target = zs[ix ^ (D % 2)]
        if tau:
            actual = head("transition"+str(ix), znext, [], U)
            assert same_list(actual, [Y, L] if ix ^ (D % 2) == 0 else [Y])
        else:
            size = n1 if ix ^ (D % 2) else n0
            actual = head("transition"+str(ix), znext, [F], F, size)
            compare = head("target"+str(ix), target, [F], F, size)
            assert same_list(actual, compare)
        active = ap(U, zi, V)
        head("state"+str(ix), active, [F], F, t1 if ix else t0)
        arms = [(K, "K"), (U, "U")]
        arms += [(q0, "H"+str(i)) for i, q0 in enumerate(ops) if type(q0) is tuple]
        if sample:
            # One H(p,q) from the actual chain, alongside K and U.
            arms = arms[:3]
        for arm, label in arms:
            actual = head(str(ix)+label, active, [arm], U, 2)
            assert same_list(actual, [znext, V]), (w, ix, label)
    tail = ["tail-a", "tail-b", "tail-c"]
    fillers = [f"v{i}" for i in range(count)]+tail
    rest = head("exit", ap(U, zs[1], V), [g]+fillers, X, final+len(tail))
    assert rest[-3:] == tail

    # The first literal chain produces its actual state by evaluating
    # a source operand. The separate table checks never enter its stack.
    if full:
        m = Machine(w, full_cap)
        raw = chain(program, R), X
        try:
            last, rest = m.wh(raw, fillers, share=V, bind=not tau)
        except Unknown as exc:
            raise Unknown((w, "chain", exc.args)) from None
        assert last == X and len(rest) == final+3 and rest[-3:] == tail
        mode = "memo" if tau else "memo-binder"
        info = mode, m.steps, m.u, m.hits, m.under, len(m.closures)
    else:
        info = "separate", "-", "-", "-", "-", "-"
    print(w, t, n, t0, t1, len(program), count, final, len(checks),
          max(cost for _, cost, _ in checks), *info, flush=True)


if __name__ == "__main__":
    print("word t n T0 T1 stages inputs residual checks max-steps "
          "mode executed U-steps hits binder-checks binder-classes "
          "(three further inputs retained)")
    for w, full, cap in [("LLD", True, 2_000_000), ("LLDDL", True, 2_000_000),
                         ("LDLLDDL", False, 2_000_000), ("LLDLD", False, 9_000_000)]:
        try:
            case(w, full=full, cap=cap, sample=not full)
        except Unknown as exc:
            print("UNKNOWN", exc, flush=True)
