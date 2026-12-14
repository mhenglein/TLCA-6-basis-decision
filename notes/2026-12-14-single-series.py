"""Raw checks of the first-repeat construction, including the S abstraction.
The interpreter uses a list of pending arguments. No eta or extensional rule.
"""
from runpy import run_path
from pathlib import Path

common = run_path(str(Path(__file__).with_name("2026-12-14-single-check.py")))
put, pad = (common[name] for name in ("put", "pad"))
K = "K"


def U(*args):
    return put("U", *args)


def execute(m, j, t):
    steps = 0

    def evaluate(node):
        nonlocal steps
        stack = []
        while True:
            while isinstance(node, tuple):
                node, right = node
                stack.append(right)
            if node == K and len(stack) >= 2:
                node = stack.pop()
                stack.pop()
            elif node == "U" and len(stack) >= 3:
                a, node, z = stack.pop(), stack.pop(), stack.pop()
                stack.append(a)
                for _ in range(j):
                    z = a, z
                stack.append(z)
                stack.extend([a]*m)
            else:
                return put(node, *(evaluate(t) for t in reversed(stack)))
            steps += 1

    return evaluate(t), steps


def example(m, j):
    assert j >= 2
    q = j-1

    def V(a, b):
        return U(a, pad(b, m))

    def block(a):
        return V(U(a), K)

    def ramp(r):
        d = K
        for _ in range(r):
            d = V(K, d)
        return d  # adds 1 + rq nested K's

    def height(s):
        # Here s = j(m-1)+4. Modulo q, the desired length is -s.
        r = 0
        while j*(1+r*q) < s+1:
            r += 1
        e = j*(1+r*q)-s-1
        M = j*m+1
        C = V(K, block(K))
        B, n = C, M
        k = (-2) % q
        while k or n < e:
            if not k:
                k = q
            B, n, k = V(C, B), n+j*M+1, k-1
        assert (n-e) % q == 0
        for _ in range((n-e)//q):
            B = V(K, B)
        return V(ramp(r), B)

    if m:
        a = pad(K, 2) if m == 1 else pad(height(j*(m-1)+4), m-2)
        for _ in range(j-1):
            a = pad(U(a), m+1)
        I = V("U", U(a))
    else:
        def flip(a):
            return V(K, block(a))

        def triple(a, b):
            return U(K, U(U(a), U(b)))

        if j % 2:
            d = triple(K, pad(K, j-1))
            for _ in range((j-3)//2):
                d = triple((K, flip((K, d))), K)
            I = U("U", flip((K, d)))
        else:
            I = flip(K)
            for _ in range(j//2-1):
                I = V(flip(K), I)
            for _ in range(j//2):
                I = V(K, I)

    # V(I,E) appends one more operand than E. Start with a small
    # depth d, then V(K,wrap) adds q to the depth. This avoids a large
    # intermediate appender when m is large.
    d = m % q + 1
    e = I
    for _ in range(q-d if d > 1 else 0):
        e = V(I, e)
    wrap = K if d == 1 else V(K, e)
    for _ in range(m//q):
        wrap = V(K, wrap)

    def L(a):
        return V(wrap, block(a))

    def front(a):
        return L(pad(a, m+1))

    def G(a, i=1):
        if i == j-1:
            return V("U", front(a))
        return V(I, G(front(a), i+1))

    def Q(a):
        return G(front(a))

    def H(f, g):
        for _ in range(j-2):
            g = Q(g)
        return G(V(front(g), Q(f)))

    def abstract(y, a):
        # Huge unchanged subtrees can occur repeatedly. Count by node
        # identity, still counting both edges into a shared subtree.
        sizes = {}
        todo = [a]
        while todo:
            t = todo.pop()
            if id(t) in sizes:
                continue
            if isinstance(t, str):
                sizes[id(t)] = int(y == t)
            elif all(id(w) in sizes for w in t):
                sizes[id(t)] = sum(sizes[id(w)] for w in t)
            else:
                todo.extend((t, *t))
        assert sizes[id(a)] == 1
        heads = []
        while isinstance(a, tuple):
            left, right = a
            if sizes[id(left)]:
                heads.append(L(right))
                a = left
            else:
                heads.append(left)
                a = right
        out = I
        for h in reversed(heads):
            out = H(h, out)
        return out

    b = abstract("y", H(("f", "y"), H("g", L(K))))
    s = H(abstract("z", (V((K, "z"), b), K)), I)
    return I, L("a"), H("f", "g"), s


def check():
    expected = ("x", ("x", "a"), ("f", ("g", "x")), (("f", "x"), ("g", "x")))
    print("m j   I   exchange   composition   S   (whole contractions)")
    for m, j in [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3),
                 (1, 4), (2, 2), (2, 3), (3, 2), (4, 4)]:
        terms = example(m, j)
        results = [execute(m, j, (v, "x")) for v in terms]
        assert tuple(v for v, _ in results) == expected
        print(m, j, *(n for _, n in results))


if __name__ == "__main__":
    check()
