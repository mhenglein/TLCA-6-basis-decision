"""Finite grammar regression. No search for basis expressions."""
from itertools import count, permutations


def trees(word):
    if len(word) == 1:
        yield word[0]
    for n in range(1, len(word)):
        for left in trees(word[:n]):
            for right in trees(word[n:]):
                yield left, right


def typable(term):
    ids = count()
    subst = {}

    def deref(t):
        while not isinstance(t, tuple) and t in subst:
            t = subst[t]
        return t

    def occurs(v, t):
        t = deref(t)
        return t == v or isinstance(t, tuple) and any(occurs(v, child) for child in t)

    def unify(a, b):
        a, b = deref(a), deref(b)
        if a == b:
            return
        if isinstance(a, tuple) and isinstance(b, tuple):
            unify(a[0], b[0])
            unify(a[1], b[1])
            return
        if isinstance(a, tuple):
            a, b = b, a
        if occurs(a, b):
            raise ValueError("recursive type")
        subst[a] = b

    def infer(t):
        if isinstance(t, str):
            return t
        value = next(ids)
        unify(infer(t[0]), (infer(t[1]), value))
        return value

    try:
        infer(term)
        return True
    except ValueError:
        return False


def spine(t):
    args = []
    while isinstance(t, tuple):
        t, q = t
        args.append(q)
    return t, args[::-1]


def applied_x(t):
    h, args = spine(t)
    return (h == "x" and bool(args)) or any(applied_x(a) for a in args)


def rightmost(t):
    while isinstance(t, tuple):
        t = t[1]
    return t


def many(n, body):
    for _ in range(n):
        body = "t", body
    return body


def slots(n, body):
    for _ in range(n):
        body = body, "t"
    return body


def shapes(n):
    for ell in range(n + 1):
        for m in range(n + 1):
            for j in range(n + 1):
                r = n - ell - m - j
                if r >= 1 and ell+j >= 1:
                    yield many(ell, slots(r, (slots(m, "b"), many(j, "x"))))
    for j in range(1, n):
        yield ("t", many(j, "x")), slots(n-1-j, "b")
    yield "t", (("t", "x"), slots(n-2, "b"))


assert typable((("t", "x"), ("b", "x")))
assert not typable(("t", "t"))
assert not typable((("t", ("b", "x")), "t"))
minimal = {("t", (("b", "x"), "t")), (("b", ("t", "x")), "t"),
           (("t", ("t", "x")), "b"), ("t", (("t", "x"), "b"))}
assert set(shapes(2)) == minimal and all(map(typable, minimal))
assert not typable((("t", "b"), ("t", "x")))
for n in range(2, 6):
    grammar = set(shapes(n))
    total = typed = residual = 0
    for w in sorted(set(permutations("t"*n + "bx"))):
        for t in trees(w):
            total += 1
            if not typable(t):
                continue
            typed += 1
            if rightmost(t) == "x" or applied_x(t):
                continue
            if all(isinstance(a, str) for a in spine(t)[1]):
                continue
            if t == (("t", "x"), slots(n-1, "b")):
                continue
            assert t in grammar, t
            residual += 1
    print(n, total, typed, residual)
