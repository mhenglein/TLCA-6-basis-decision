"""Literal K,U programs for U t b x = b (t x) b. Each tuple is a spine."""
from hashlib import sha256

K, U = ("K",), ("U",)


def app(h, *args):
    return h + args


def delay(depth, term=K):
    for _ in range(depth):
        term = app(K, term)
    return term


def head(term):
    """Apply complete rules to the front of a spine. No sharing of results."""
    for n in range(5_000_001):
        if term[0] == "K" and len(term) >= 3:
            term = term[1] + term[3:]
        elif term[0] == "U" and len(term) >= 4:
            _, t, b, x = term[:4]
            term = b + (app(t, x), b) + term[4:]
        else:
            return term, n
    raise RuntimeError("No result within control budget")


def observe(term, expect):
    spine, total = head(term)
    assert spine[0] == expect[0] and len(spine) == len(expect)
    for arg, desired in zip(spine[1:], expect[1:]):
        total += observe(arg, desired)
    return total


def encode(t):
    """Prefix grammar 1 left right, 0 leaf. Checks literal unshared size."""
    return "1" * (len(t)-1) + "0" + t[0] + "".join(encode(q) for q in t[1:])


def first(d):
    return app(U, app(U, app(K, d)), app(U, K))


def second(d):
    return app(U, U, app(U, app(K, app(U, app(K, d)))))


def programs():
    ctrls = [app(U, K, app(U, K))]
    ctrls += [second(delay(d)) for d in (11, 19, 27)]
    ctrls += [first(delay(30))] * 4
    frames = [app(U, a) for a in reversed(ctrls)] + [U] + [K] * 7
    p = [K]
    for r in frames:
        p.append(app(U, r, p[-1]))
    for j in range(2, 9):
        assert head(app(ctrls[j-1], p[17-2*j]))[0] == delay(4*j-5)
    return p


D = programs()[-1]


def compose(f, g):
    return app(U, g, app(U, f, D))


def flip(a):
    d3 = compose(K, D)
    d5 = compose(D, d3)
    bridge = compose(app(U, d3, first(a)), compose(U, U))
    return app(U, bridge, app(U, app(K, d5)))


I = compose(flip(K), K)


def count(t, name):
    return (t[0] == name) + sum(count(a, name) for a in t[1:])


def abstract(x, t):
    """Eliminate one free letter in an affine applicative expression."""
    if not count(t, x):
        return app(K, t)
    if t == (x,):
        return I
    op, arg = t[:-1], t[-1]
    if count(arg, x):
        assert not count(op, x)
        return compose(op, abstract(x, arg))
    return compose(flip(arg), abstract(x, op))


def check():
    x, y, a, b = [(v,) for v in "xyab"]
    # A failure of the tentative odd-arity invariant.
    c = app(U, K)
    e = app(U, c, app(U, delay(3)))
    h = app(U, app(U, c), e)
    z = app(K, app(x, app(U, x)))
    assert head(app(U, U, h, x)) == (
        app(x, app(U, x), z, app(c, z), e, app(c, e), h), 20)
    print("Parity counterexample: 6 operands after 20 contractions")
    encoded = encode(D)
    assert set(encoded) == set("01KU") and encoded.count("0") == 259
    print("D leaves", encoded.count("0"), "prefix SHA-256", sha256(encoded.encode()).hexdigest())
    assert head(app(D, x)) == (delay(2, x), 5830)
    assert head(app(D, x, a, b)) == (x, 5832)
    print("Seven triggers and D passed. D x a b takes 5832 contractions.")
    for label, term, target, steps in (
            ("composition", app(compose(a, b), x), app(a, app(b, x)), 5834),
            ("exchange", app(flip(a), x), app(x, a), 46681),
            ("identity", app(I, x), x, 52515)):
        total = observe(term, target)
        assert total == steps
        print(label, total)
    target = app(a, x, app(b, y))
    p = abstract("y", abstract("x", target))
    assert all(count(p, v) == 1 for v in "ab") and set(encode(p)) == set("01KUab")
    print("Four-leaf probe on the open tree", observe(app(p, y, x), target))
    q = abstract("a", abstract("b", p))
    encoded = encode(q)
    assert set(encoded) == set("01KU")
    print("Closed four-argument tree", encoded.count("0"), "leaves,",
          observe(app(q, a, b, y, x), target), "contractions")
    print("Closed prefix SHA-256", sha256(encoded.encode()).hexdigest())


if __name__ == "__main__":
    check()
