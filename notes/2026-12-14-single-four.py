"""Literal four-leaf census and action controls. No program search."""
from collections import Counter
from itertools import permutations, product


def trees(doubled):
    for a, b, c, d in sorted(set(permutations("tbx" + doubled))):
        yield (((a, b), c), d)
        yield ((a, (b, c)), d)
        yield ((a, b), (c, d))
        yield (a, ((b, c), d))
        yield (a, (b, (c, d)))


def spine(p):
    args = []
    while type(p) is tuple:
        p, q = p
        args.insert(0, q)
    return p, args


def leaves(p, offset=0):
    if type(p) is tuple:
        yield from leaves(p[0], offset+1)
        yield from leaves(p[1], offset-1)
    else:
        yield p, offset


def alphabet(p):
    return {a for a, _ in leaves(p)}


def replace(p, env):
    if type(p) is tuple:
        return tuple(replace(x, env) for x in p)
    return env[p]


def protected(p):
    h, args = spine(p)
    if h == "X":
        return bool(args)
    return all(map(protected, args))


def loose(p):
    h, args = spine(p)
    return h == "X" or all(a == "X" or protected(a) for a in args)


def first(p):
    h, args = spine(p)
    return h == "t" and any(
        all(alphabet(a) == {"t"} or spine(a)[0] == "b" for a in args[:i])
        and all("b" not in alphabet(a) for a in args[i:])
        for i in range(len(args)+1)
    )


def tests(p):
    # Evaluate the actual syntactic predicates on literal inputs.
    # Each unmarked leaf is an opaque constant.
    def mark(cs):
        return replace(p, dict(zip("tbx", cs)))
    return ("x" not in alphabet(p[0])
            or protected(mark("FFX"))
            or all(loose(mark(cs)) for cs in product("FX", repeat=3))
            or all(k >= {"t": 1, "b": 0, "x": -1}[v] for v, k in leaves(p))
            or all(k % 2 == (v != "b") for v, k in leaves(p))
            or first(p)
            or p in {((a, (a, "x")), b) for a, b in permutations("tb")})


def put(p, *args):
    for arg in args:
        p = p, arg
    return p


def diag(a, b, n):
    q = b
    for _ in range(n):
        q = a, q
    return (a, "x"), q


def head(rule, p, *args):
    p = put(p, *args)
    for _ in range(500):
        h, rest = spine(p)
        if h == "K" and len(rest) >= 2:
            p = put(rest[0], *rest[2:])
        elif h == "U" and len(rest) >= 3:
            p = put(replace(rule, dict(zip("tbx", rest))), *rest[3:])
        else:
            return p
    raise AssertionError("Action control exceeded its limit")


def check():
    full = set()
    for dup in "tbx":
        pool = list(trees(dup))
        assert len(pool) == len(set(pool)) == 60 and full.isdisjoint(pool)
        assert all(Counter(a for a, _ in leaves(p)) == Counter("tbx" + dup)
                   for p in pool)
        full.update(pool)
    earlier = full - set(trees("x"))
    rest = {p for p in earlier if not tests(p)}
    loop = ("b", ("t", "x")), "b"
    assert rest == {loop, diag("b", "t", 1), diag("t", "b", 1)}
    print("Earlier repeats", len(earlier), "initial exclusions", len(earlier-rest))
    print("Iterated diagonal base cases", len(rest-{loop}), "residual", loop)
    positive = {(("t", "x"), ("b", "x")), (("b", "x"), ("t", "x"))}
    assert positive <= set(trees("x")) and not any(map(tests, positive))
    # Use the decision theorem C040 and the independently replayed C048.
    positive.add(loop)
    assert len(positive) == 3 and positive <= full
    print("Combined with C040 and C048", len(full), "excluded", len(full)-len(positive),
          "positive", len(positive))
    identity = put("U", "K", "K")
    for n in range(1, 13):
        rule = diag("t", "b", n)
        p = "U", identity
        assert head(rule, identity, "X") == "X"
        val = head(rule, p, "X", (p, "Y"))
        h, args = spine(val)
        assert h == "X" and len(args) == 1 and head(rule, args[0]) == "Y"
        rule = diag("b", "t", n)
        assert head(rule, identity, "X") == "X"
        assert head(rule, "U", "X", "K", "F") == "F"
    assert head(loop, identity, "X") == ("K", "X")
    print("Action checks passed for both orders, powers 1 through 12")


if __name__ == "__main__":
    check()
