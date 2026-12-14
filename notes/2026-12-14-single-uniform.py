"""Independent affine-probe and pair-decoder controls. P is supplied."""
from functools import cache
from itertools import product, permutations
from runpy import run_path

base = run_path("notes/2026-12-14-single-check.py")
put, subst = base["put"], base["subst"]
shapes = run_path("notes/2026-12-14-single-four.py")
leaves = shapes["leaves"]


def h(f, g):
    return put("P", put("P", ("K", f), g), "K", "K")


identity = put("P", "K", "K", "K")


def turn(f):
    return put("P", identity, ("K", f), "K")


def abstract(name, t):
    if t == name:
        return identity
    if isinstance(t, str):
        return "K", t
    a, b = t
    aa, bb = any(v == name for v, _ in leaves(a)), any(v == name for v, _ in leaves(b))
    assert not (aa and bb)
    if aa:
        return h(turn(b), abstract(name, a))
    if bb:
        return h(a, abstract(name, b))
    return "K", t


B = abstract("a", abstract("b", h("a", "b")))
T = abstract("a", turn("a"))
pair = abstract("a", put(B, (T, (T, "a")), put(B, B, T)))


@cache
def mark(d):
    return identity if d == 0 else put(B, (B, mark(d-1)), pair)


@cache
def peel(d):
    if not d:
        return identity
    return abstract("p", put(peel(d-1), ("p", "K"), "K"))


def select(t, name, d, targets):
    # Number all occurrences and let targets select any one or two.
    if isinstance(t, str):
        assert t == name and len(targets) == 1 and 0 in targets
        return targets[0]
    left, right = t
    cut = sum(v == name for v, _ in leaves(left))
    lh = {i: f for i, f in targets.items() if i < cut}
    rh = {i-cut: f for i, f in targets.items() if i >= cut}
    if lh:
        l = select(left, name, d, lh)
    if rh:
        r = h(select(right, name, d, rh), peel(d-len(base["spine"](right)[1])))
    if not rh:
        return h(l, turn("K"))
    if not lh:
        return h(r, turn(("K", identity)))
    # Lean chooses f in the left child. Also exercise the reverse order.
    receiver = put(B, (l, "a"), r) if "f" in lh.values() else h(turn((l, "a")), r)
    return turn(abstract("a", receiver))


def build(body, name, i, j):
    d = sum(1 for _ in leaves(body))
    start = put("U", *((mark(d), "x" if a == name else "K") for a in "tbx"))
    decoder = h(select(body, name, d, {i: "f", j: "g"}),
                peel(d-len(base["spine"](body)[1])))
    return decoder, start


def head(term, rule):
    # The only privileged operation besides K,U is the affine P rule.
    args = []
    for n in range(100_000):
        while isinstance(term, tuple):
            term, arg = term
            args.append(arg)
        if term == "K" and len(args) >= 2:
            term = args.pop()
            args.pop()
        elif term == "U" and len(args) >= 3:
            term = subst(rule, {v: args.pop() for v in "tbx"})
        elif term == "P" and len(args) >= 4:
            a, b, y, x = [args.pop() for _ in range(4)]
            term = put(a, x, (b, y))
        else:
            return term, args[::-1], n
    raise RuntimeError("Control budget exceeded")


def check_s(program, rule):
    f, arg, n = head(program, rule)
    assert f == "f" and len(arg) == 2
    z, rest, m = head(arg[0], rule)
    assert z == "x" and not rest
    g, more, q = head(arg[1], rule)
    assert g == "g" and len(more) == 1
    w, rem, r = head(more[0], rule)
    assert w == "x" and not rem
    return n+m+q+r


def check():
    count = total = largest = 0
    for choices in product("tbx", repeat=4):
        a, b, c, d = choices
        pool = [(((a, b), c), d), ((a, (b, c)), d), ((a, b), (c, d)),
                (a, ((b, c), d)), (a, (b, (c, d)))]
        for rule in pool:
            total += 1
            for v in "tbx":
                for i, j in permutations(range(choices.count(v)), 2):
                    n = check_s(build(rule, v, i, j), rule)
                    largest = max(n, largest)
                    count += 1
    assert total == 405 and count == 1620
    print("With P supplied:", total, "bodies,", count, "ordered leaf pairs, max steps", largest)
    for v in "tbx":
        for shape in ("left", "right"):
            body = v
            for _ in range(8):
                body = (v, body) if shape == "right" else (body, v)
            check_s(build(body, v, 0, 8), body)
    print("Six nine-leaf extremes passed with P supplied")
    # A three-leaf linear test can be passed by a rule that fails.
    count = 0
    for abc in permutations("tbx"):
        a, b, c = abc
        for tree in (((a, b), c), (a, (b, c))):
            dup = subst(tree, {"t": ("t", "t"), "b": "b", "x": "x"})
            assert base["normal"](put("U", ("K", "t"), "b", "x"), dup) == tree
            count += 1
    print("All", count, "three-leaf false positives checked without P")


if __name__ == "__main__":
    check()
