"""Check parity decoders and closed factor chains with a whole-rule evaluator."""
from runpy import run_path

base = run_path("notes/2026-12-14-single-check.py")
put, pad, blocks = base["put"], base["pad"], base["bodies"]
K, U, E = "K", "U", "3"


def W(f, g):
    return (U, f), g


def degree(b):
    n = 0
    while isinstance(b, tuple):
        b = b[0]
        n += 1
    return n


def weight(b):
    if b == "x":
        return 4
    spine = base["spine"](b)[1]
    return 4+len(spine)+weight(spine[0])


def leaves(b, prefix=()):
    if b == "x":
        yield prefix
    else:
        for i in range(2):
            yield from leaves(b[i], prefix+(i,))


def head(block, tree, supplied=False):
    pending = []
    for n in range(500_000):
        while type(tree) is tuple:
            tree, x = tree
            pending.append(x)
        if tree == K and len(pending) >= 2:
            tree = pending.pop()
            pending.pop()
        elif tree == U and len(pending) >= 3:
            a, tree, z = pending.pop(), pending.pop(), pending.pop()
            pending.extend((base["subst"](block, {"x": z}), (a, z)))
        elif tree == E and supplied and len(pending) >= 1:
            tree = pad(pending.pop(), 3)
        else:
            return tree, pending[::-1], n
    raise RuntimeError("No conclusion within control budget")


def bare(block, tree, supplied=False):
    h, args, n = head(block, tree, supplied)
    assert h == "X" and not args
    return n


def choose(r, e3, path):
    # The closed E3 is used for G. In conditional controls it is supplied.
    ell = degree(r)
    assert ell % 2 == 0 and len(path) % 2 == 1

    def G(f, g, h):
        return W(h, W(g, W(f, e3)))

    B = W(K, W(K, e3))
    def L(a):
        return W(U, W((U, (K, B)), (U, pad(a, ell+1))))

    d = K
    for _ in range(ell//2):
        d = W(d, e3)
    A = G(U, (U, U), G((U, (U, (K, B))), U, d))
    H = W(L(K), e3)
    C = G((U, A), (U, L(H)), L(e3))
    pair = G(C, U, A)
    capacity = sum(1 for _ in leaves(r))
    marker = K
    for _ in range(capacity):
        marker = G(L(W(K, W(marker, e3))), U, pair)

    left, right = [K, e3, K], [K, (K, K)]
    def peel(t):
        j = capacity-degree(t)
        return [K]*(j+1) + left*j
    args, at = peel(r), r
    for turn in path:
        at = at[turn]
        args += right+peel(at) if turn else left
    assert at == "x" and len(args) % 2 == 0
    d = G(L(K), W(K, (K, K)), marker)
    for a, b in zip(args[::2], args[1::2], strict=True):
        d = G(L(b), L(a), d)
    return G(K, K, d)


def low(r, d, depth):
    assert depth >= 2
    for _ in range((depth-2)//2):
        d = W(d, W(U, (U, (K, K))))
    if depth % 2 == 0:
        return d
    if degree(r) % 2 == 1:
        three = d
        for _ in range((degree(r)-1)//2):
            d = W(d, three)
        return W(d, W(K, W(K, (K, K))))
    path = min((p for p in leaves(r) if len(p) % 2), key=len)
    return choose(r, d, path)


def chain(factors):
    h = len(factors)
    assert len(set(map(weight, factors))) == 1
    r = "x"
    for t in reversed(factors):
        r = t, r
    a = pad(K, weight(t))
    L = W((U, (K, a)), (U, (K, K)))
    p = W(U, W((U, L), W(K, (K, K))))
    for _ in range(h-1):
        p = W(K, p)
    d = W(p, (U, pad(K, 4)))
    n = bare(r, put(d, "X", *(["f"]*(h-3))))
    end = bare(r, put(low(r, d, h-3), "X", "f", "g"))
    return h, weight(t), degree(r), n, end


def check():
    times = []
    for leaves_n in range(1, 7):
        for r in blocks(0, 0, leaves_n):
            if degree(r) % 2:
                continue
            for path in leaves(r):
                if len(path) % 2:
                    d = choose(r, E, path)
                    times.append(bare(r, put(d, "X", "f", "g"), supplied=True))
    assert len(times) == 61
    print("E3 supplied, 61 odd paths at even head arity, maximum steps", max(times))
    print("Closed K,U runs (height, weight, head arity, initial steps, depth-two steps)")
    square = ("x", "x")
    for h in range(5, 11):
        print(chain([square]*h))
    for n in (6, 7):
        for head in ("x", square):
            for a in (2, 3):
                factors = [put("x", head, *([y]*(a-1))) for y in ["x", square]]
                print(chain([factors[i % 2] for i in range(n)]))


if __name__ == "__main__":
    check()
