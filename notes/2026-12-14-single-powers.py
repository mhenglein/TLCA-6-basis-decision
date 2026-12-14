"""Closed K,U trees for the full two-list family with 1 ≤ J ≤ r and r ≥ 2.

Evaluate by substituting in the literal body, with no intermediate lemmas,
extra primitives or arithmetic shortcuts for the padding and selector steps.
"""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-gain.py")
family, subst, K, U = (lib[name] for name in ("family", "subst", "K", "U"))


def pad(depth, x):
    assert depth >= 0
    return lib["pad"](x, depth)


def chain(m, operators, receiver):
    for a in reversed(operators):
        receiver = (U, a), pad(m, receiver)
    return receiver


def check_closed(p):
    pending, seen = [p], set()
    while pending:
        p = pending.pop()
        if isinstance(p, str):
            assert p in (K, U)
        elif id(p) not in seen:
            assert isinstance(p, tuple) and len(p) == 2
            seen.add(id(p))
            pending.extend(p)
    return len(seen)


def run(body, p, n, k):
    # Count whole contractions. None of the input symbols is a primitive.
    stack = list(range(n)) + ["X"]
    for count in range(12_000_000):
        while isinstance(p, tuple):
            p, a = p
            stack.append(a)
        if p == K and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == U and len(stack) >= 3:
            p = subst(body, {"t": stack.pop(), "b": stack.pop(), "x": stack.pop()})
        else:
            assert p == "X" and len(stack) == k, (p, len(stack), k)
            return count
    raise RuntimeError("Control limit reached, no conclusion")


def zero(j, r, stages=None):
    def W(a, b):
        return (U, a), b

    def H(p, a):
        return W((U, p), (U, a))

    def peel(s, x):
        c = pad(r-1, x)
        for _ in range(s-1):
            c = pad(r, (U, (K, c)))
        return c

    h0 = (j+2)*r
    h = (j+1)*h0 + r
    n = j*j*h + (j+1)*r
    t = (j+1)*n
    i = j*h0 + r-1
    c = pad(r+1, (U, pad(h+t+2*r-4, U)))
    a = pad(i-1, K)
    p = pad(t+2*r-(j*r+2)-i-3, U)
    b = pad(t+2*r-(j*r+3)-i-3, U)
    v = U, W(H(c, a), H(p, b))
    g = U, pad(t-j*r-1, (U, (K, peel(2*j-1, K))))
    receiver = W(U, (U, (K, peel(j, U))))
    if stages is None:
        stages = 7*r-4
    program = chain(0, [g]+[K]*stages+[U, U, v], receiver)
    return program, (4*j-2)*r+2 + j*(stages-(7*r-4)), j*r+1


def peel(total, s, e):
    a = pad(total-1+e, K)
    for _ in range(s-1):
        a = pad(total, (U, a))
    return a


def adjust(total, j, r):
    s = (-r) % j
    if not s:
        return [K]*((j*total-r)//j)
    length, rem = divmod(j*j*(total-2)-r-s, j)
    assert rem == 0 and length >= 1
    ops = [K]*(length-1)
    for e in [1]*s + [0]*(j-s):
        ops += [U] + [K]*total + [(U, peel(total, j, e))]
    return ops + [K]


def positive(m, j, r, *, formal=False):
    def W(a, b):
        return (U, a), pad(m, b)

    def H(p, a):
        return W((U, p), (U, a))

    total, block = m+r, m+2*r
    h0 = j*total+block
    short = m == j == 1
    extra = int(m == 1 and j == r)
    f = total if short else total-1 if j < r else 0
    q, rem = divmod((j-1)*h0+j*total, j)
    delta = rem+1
    h1 = h0+f*(r-j)
    h2 = j*h0+block
    h3 = (j+1)*h0+r+q*(r-j)
    h = j*(h1+h2)+h3+2*r
    n = j*h+block
    u = j*(h1+h2)+delta
    i = n+u-1
    distance = total-delta+extra

    def depth(t):
        return t-i+total-1

    if m >= 3:
        k = j*n+h+r-2
    elif m == 2:
        k = (j+1)*n+r-2
    else:
        k = j*n+2*r-1
    v = pad(depth(h+n+2*total-2), U)
    b = pad(k+total if short else n+2*total-3, U)
    if formal:
        # Total natural subtraction, including unused coefficients.
        w = pad(max(0, depth(k))+(m == 1), U)
        y = max(0, depth(k+total+extra))
    else:
        w = K if short else pad(depth(k)+(m == 1), U)
        y = total+1 if short else depth(k+total+extra)
    a = pad(y+(distance == 2*r), U)
    c = pad(i-1, (U, pad(y+h0-1, U)))
    middle = W(H(K, K), (U, a))

    def make(first, second, left, right):
        front = chain(m, [K]*f, H(first, second))
        back = chain(m, [K]*q, W(H(left, w), H(right, K)))
        return W(front, W(middle, back))

    if m >= 3:
        alt = make(pad(n+h+block-2, U), K, K, K)
        p = pad(depth(2*n-1)+m-2, alt)
    elif m == 2:
        p = pad(depth(2*n+2*r+1), U)
    else:
        p = pad(depth(2*n-1)+r-1, U)
    g = U, pad(n-2*r+1, (U, peel(total, 2*j-1, 0)))
    ops = adjust(total, j, r)
    parity = (len(ops)+3)*r if formal else len(ops)+1
    d = 10*total+20+parity % 2
    program = chain(m, [g]+[K]*d+[U, U]+ops+[(U, make(c, b, p, v))], U)
    erased = (2*j+1)*total+2*r-4*j-1
    return program, j*d-erased+3-r, j*total+1


def check(m, j, r):
    assert r >= 2 and 1 <= j <= r
    p, n, k = positive(m, j, r) if m else zero(j, r)
    assert n-k > r
    nodes = check_closed(p)
    steps = run(family(m, j, r), p, n, k)
    print(m, j, r, n, k, n-k, nodes, steps)


if __name__ == "__main__":
    print("m J r inputs residual gain distinct_application_nodes whole_steps")
    for pair in [(1, 2), (1, 5), (2, 2), (2, 3), (3, 3), (3, 4)]:
        for leading in range(4):
            check(leading, *pair)
    for case in [(0, 3, 6), (1, 3, 5), (1, 2, 6), (2, 2, 5), (6, 1, 3)]:
        check(*case)
