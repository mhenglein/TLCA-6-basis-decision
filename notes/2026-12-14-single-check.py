"""Count input syntax. Replay explicit open S witnesses. No program search."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb


@cache
def bodies(t, b, x):
    if t+b+x == 1:
        return ("t"*t + "b"*b + "x"*x,)
    return tuple((l, r)
                 for i, j, k in product(range(t+1), range(b+1), range(x+1))
                 if 0 < i+j+k < t+b+x
                 for l in bodies(i, j, k)
                 for r in bodies(t-i, b-j, x-k))


def spine(tree):
    args = []
    while isinstance(tree, tuple):
        tree, right = tree
        args.append(right)
    return tree, args[::-1]


def put(head, *args):
    for arg in args:
        head = head, arg
    return head


def subst(term, env):
    if isinstance(term, str):
        return env[term]
    return subst(term[0], env), subst(term[1], env)


def normal(term, rule):
    """Contract whole rules on demand. A failed positive check raises."""
    while True:
        tag, args = spine(term)
        if tag == "K" and len(args) >= 2:
            term = put(args[0], *args[2:])
        elif tag == "U" and len(args) >= 3:
            body = subst(rule, dict(zip("tbx", args)))
            term = put(body, *args[3:])
        else:
            return put(tag, *(normal(a, rule) for a in args))


def pad(f, n):
    for _ in range(n):
        f = "K", f
    return f


def constructor(head, ps, qs):
    """Literal tree with leaves K,U,f,g; qs includes its terminal x."""
    def pair(p, q):
        a, b = pad(p, len(ps)-1), pad(q, len(qs)-1)
        return put("U", a, b) if head == "t" else put("U", b, a)

    def compose(p, q):
        return pair(("K", p), q)

    degree = len(spine(ps[-1])[1])
    if not degree:
        return pair("f", "g")
    project = pair("K", "K")
    tower = "K"
    for _ in range(degree-1):
        tower = compose("K", tower)
    return compose(pair("f", compose("g", project)), tower)


def offsets(tree, current=0):
    if isinstance(tree, str):
        yield tree, current
    else:
        yield from offsets(tree[0], current-1)
        yield from offsets(tree[1], current+1)


def early(body):
    a, args = spine(body)
    if a == "x":
        return "head"
    b = "b" if a == "t" else "t"
    for i, child in enumerate(args):
        name, qs = spine(child)
        if name != b:
            continue
        ps, rs = args[:i], args[i+1:]
        if "x" not in qs:
            return "no-inner"
        if not (ps or rs):
            return "last-only"
        if qs[-1] != "x":
            return "inner-end"
        if not rs:
            witness = constructor(a, ps, qs)
            assert normal((witness, "x"), body) == (("f", "x"), ("g", "x"))
            return "positive"
        if all(d <= {"t": -1, "b": 0, "x": 1}[v] for v, d in offsets(body)):
            return "weight"
        if not ps and a == "t":
            return "first-head"
        return "UNKNOWN"
    return "hidden"


def classify(body):
    if body == (("b", ("t", "x")), ("x", "x")):
        return "arity"
    return early(body)


def no_square(p):
    return isinstance(p, str) or p != ("x", "x") and all(map(no_square, p))


def check():
    print("x   total   ruled_out   positive   UNKNOWN   no_xx   no_xx_positive")
    for n in range(7):
        pool = bodies(1, 1, n)
        assert len(pool) == len(set(pool)) == (n+1)*comb(2*n+2, n+1)
        outcomes = {p: classify(p) for p in pool}
        counts = Counter(outcomes.values())
        simple = Counter(v for p, v in outcomes.items() if no_square(p))
        assert not simple["UNKNOWN"] and simple["positive"] == 2*max(n-1, 0)
        if n == 2:
            assert counts == Counter(head=30, hidden=12, positive=2, weight=2,
                                     **{"no-inner": 12, "last-only": 2})
            assert {p for p, v in outcomes.items() if v == "positive"} == {
                (("t", "x"), ("b", "x")), (("b", "x"), ("t", "x"))}
        pos, unk = counts["positive"], counts["UNKNOWN"]
        print(n, len(pool), len(pool)-pos-unk, pos, unk, simple.total(), simple["positive"])
        if n == 3:
            assert not unk and pos == 6 and counts["arity"] == 1

    # For the swapped rule the failed exchange invariant would make
    # V (K f) K x live, yet this term reduces to f.
    swapped = (("b", ("t", "x")), ("x", "x"))
    assert normal(put("U", ("K", "f"), "K", "x"), swapped) == "f"
    early = (("b", ("t", "x")), "t")
    assert normal(put("U", "K", ("U", "f"), "x"), early) == ("x", "f")
    assert all((d-i) % 2 == 0 for v, d in offsets(early)
               for i in [{"t": 3, "b": 2, "x": 1}[v]])
    print("Controls passed")


if __name__ == "__main__":
    check()
