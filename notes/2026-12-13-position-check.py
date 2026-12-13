"""Enumerate the *bodies* with t,b,x,x. This never bounds witness size."""
from collections import Counter
from itertools import permutations


def trees(word):
    if len(word) == 1:
        yield word[0]
    for n in range(1, len(word)):
        for p in trees(word[:n]):
            for q in trees(word[n:]):
                yield p, q


def spine(tree):
    args = []
    while isinstance(tree, tuple):
        tree, q = tree
        args.append(q)
    return tree, args[::-1]


def position(tree):
    head, args = spine(tree)
    if head == "x":
        return "last head"
    other = "b" if head == "t" else "t"
    for p in args:
        b, xs = spine(p)
        if b == other:
            if "x" not in xs:
                return "no bare nested x"
            if args[-1] == p and args[-2:-1] == ["x"] and xs[-1] == "x":
                return "positive"
            return "unclassified"
    return "hidden older name"


def syntaxes(a, b):
    return {((a, "x"), (b, "x")), ((a, (b, "x")), "x"), (a, ((b, "x"), "x"))}


pool = {tree for word in set(permutations("tbxx")) for tree in trees(word)}
assert len(pool) == 60
passed = {t for t in pool if position(t) in ("positive", "unclassified")}
assert passed == syntaxes("t", "b") | syntaxes("b", "t")
assert {t for t in passed if position(t) == "positive"} == {
    (("t", "x"), ("b", "x")), (("b", "x"), ("t", "x"))
}
print(dict(sorted(Counter(position(t) for t in pool).items())))
