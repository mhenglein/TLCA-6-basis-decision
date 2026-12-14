"""Head-reduce literal K,U trees. Substitution uses the actual input body."""
from runpy import run_path

base = run_path("notes/2026-12-14-single-check.py")
put, pad, subst = base["put"], base["pad"], base["subst"]


def cascade(h):
    term = "x"
    for _ in range(h):
        term = ("x", "x"), term
    return term


def head(body, tree):
    stack = []
    for n in range(500_001):
        while type(tree) is tuple:
            tree, y = tree
            stack.append(y)
        if tree == "K" and len(stack) >= 2:
            tree = stack.pop()
            stack.pop()
        elif tree == "U" and len(stack) >= 3:
            tree = subst(body, {v: stack.pop() for v in "tbx"})
        else:
            return tree, stack[::-1], n
    raise RuntimeError("No conclusion within the control budget")


def leaves(tree):
    if type(tree) is tuple:
        return leaves(tree[0]) + leaves(tree[1])
    assert tree in ("K", "U")
    return 1


def check(body, d, depth):
    f, r, n = head(body, put(d, "X", *(["F"]*depth)))
    assert f == "X" and not r
    return leaves(d), n


def create(h, inner):
    r = cascade(h)
    if inner:
        body = ("b", put("t", r, "x")), "x"
        w = lambda a: ("U", ("K", a))
        end = put("U", "K", "K")
    else:
        body = ("b", ("t", "x")), r
        w = lambda a: ("U", a)
        end = put("U", "K", ("K", "K"))
    def call(a, b):
        return w(a), b
    ka = pad("K", 6)
    p = end
    for a in [w(w(ka)), "U"] + ["K"]*(h-2 if inner else h-1):
        p = call(a, p)
    box = lambda c: call(w(ka), w(("K", c)))
    return body, w, call, end, p, box


def outside(h):
    body, w, call, end, p, box = create(h, False)
    # A limitation of the selected-copy estimate even at h = 1.
    t = box(pad("X", 2))
    assert head(body, (t, t)) == ("K", [], 12)
    assert head(body, (t, ("K", "K"))) == ("X", [], 8)
    root = put(end, t, *(["F"]*(h+1)), ("K", "K"))
    assert head(body, root) == ("X", [], 11+13*h)
    if h < 7:
        return
    j = call("K", end)
    d = call(p, w(pad("K", 2)))
    check(body, d, h-5)
    for _ in range((h-7)//2):
        d = call(d, j)
    if h % 2 == 0:
        three = d
        check(body, three, 3)
        for _ in range((3*h+4)//2):
            d = call(d, three)
        f = call("U", call("U", call("K", "U")))
        x, r, _ = head(body, (f, "X"))
        assert x == "X" and len(r) == 3*h+4
        check(body, d, 3*h+7)
        d = call(d, f)
    return check(body, d, 2)


def inside(h):
    body, w, call, end, p, box = create(h, True)
    d = call(p, w(pad("K", 2)))
    k = h-5
    check(body, d, k)
    while k >= 5:
        d = call(d, end)
        k -= 3
    if k == 4:
        d = call(call(d, d), box("K"))
        k = 3
    if k == 3:
        d = call(call(d, d), end)
    return check(body, d, 2)


if __name__ == "__main__":
    ext = {h: outside(h) for h in range(1, 23)}
    print("Selected-copy counterexample checked at h = 1 through 22")
    print("Trailing block h, (leaves, steps) for depth two")
    print({h: a for h, a in ext.items() if a})
    print("Inner block h, (leaves, steps) for depth two")
    print({h: inside(h) for h in range(7, 21)})
