"""Witness checks for repeated-first lists. P denotes the single projection
assumed in conditional controls. Its use there gives no verdict on K,U.
"""
from functools import cache
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("2026-12-14-single-series.py")))
U, put, K, pad = (lib[name] for name in ("U", "put", "K", "pad"))


def evaluate(term, m, j, r, depth):
    """Use a pending argument stack. Trees in the stack can share storage."""
    steps = 0

    def normal(node):
        nonlocal steps
        stack = []
        while True:
            while isinstance(node, tuple):
                node, arg = node
                stack.append(arg)
            if node == K and len(stack) >= 2:
                node = stack.pop()
                stack.pop()
            elif node == "U" and len(stack) >= 3:
                a, node, z = stack.pop(), stack.pop(), stack.pop()
                for _ in range(j):
                    z = a, z
                stack.extend([a]*r + [z] + [a]*m)
            elif node == "P" and stack:
                assert depth > 1
                node = pad(stack.pop(), depth)
            else:
                return put(node, *(normal(w) for w in reversed(stack)))
            steps += 1

    return normal(term), steps


def abstract(y, p, identity, flip, compose):
    """One occurrence of y. Compute its path iteratively on the shared tree."""
    sizes = {}
    todo = [p]
    while todo:
        t = todo.pop()
        if id(t) in sizes:
            continue
        if isinstance(t, str):
            sizes[id(t)] = int(t == y)
        elif all(id(w) in sizes for w in t):
            sizes[id(t)] = sum(sizes[id(w)] for w in t)
        else:
            todo.extend((t, *t))
    assert sizes[id(p)] == 1
    ops = []
    while isinstance(p, tuple):
        a, b = p
        if sizes[id(a)]:
            ops.append(flip(b))
            p = a
        else:
            ops.append(a)
            p = b
    assert p == y
    out = identity
    for a in reversed(ops):
        out = compose(a, out)
    return out


def example(m, j, r):
    assert m >= 0 and j >= 1 and (r >= 2 or j == r == 1)
    depth = r//j + 1
    W = K if depth == 1 else "P"
    inc = j*depth-r
    surplus = j*(m+r-2)+r

    def V(a, b):
        return U(a, pad(b, m))

    def lower(b, penultimate):
        def prepare(a):
            return a if m else (K, a)

        a = pad(b, m+r-int(penultimate))
        for _ in range(j-1):
            a = pad(U(prepare(a)), m+r)
        return V("U", U(prepare(a)))

    @cache
    def D(t):
        d, w = 1, K
        if r == 1:
            assert t > 0
            for _ in range(t-1):
                w = V(W, w)
            return w
        # A gap A*S+B with 0 ≤ B ≤ A is B steps of S+1 and A-B of S.
        while d < t or (d-t) % surplus > (d-t)//surplus:
            d += inc
            w = V(W, w)
        a, b = divmod(d-t, surplus)
        for i in range(a):
            w = lower(w, i < b)
        return w

    def L(a, p=0):
        return V(D(m+r), V(U(a), D(2*r-1+p)))

    def G(a, i=1):
        v = L(pad(a, m+r), r-1)
        return V("U", v) if i == j-1 else V(I, G(v, i+1))

    def Q(a):
        return G(L(pad(a, m+r)))

    def H(f, g):
        if j == 1:
            return V(g, V(f, D(2*r)))
        for _ in range(j-2):
            g = Q(g)
        for _ in range(r):
            f = Q(f)
        return G(V(L(pad(g, m+r)), f))

    I = H(L(K), K) if r == 1 else D(0)
    b = abstract("y", H(("f", "y"), H("g", L(K))), I, L, H)
    d = H(D(r-1), b) if r > 1 else b
    w = H(L(K), H(L(pad(d, m)), H("U", K)))
    s = H(w, I)
    return depth, (I, L("f"), H("f", "g"), s)


def check():
    print("m J R  d  primitives   I   exchange   composition   S   (whole contractions)")
    expected = ("x", ("x", "f"), ("f", ("g", "x")), (("f", "x"), ("g", "x")))
    for m, j, r in [(0, 3, 2), (0, 4, 2), (0, 5, 3), (1, 3, 2), (2, 3, 2),
                    (0, 1, 1), (1, 1, 2), (0, 2, 2),
                    (1, 3, 3), (0, 3, 5)]:
        d, terms = example(m, j, r)
        results = [evaluate((term, "x"), m, j, r, d) for term in terms]
        assert tuple(v for v, _ in results) == expected
        print(m, j, r, d, "K,U" if d == 1 else "K,U,P", *(n for _, n in results))


if __name__ == "__main__":
    check()
