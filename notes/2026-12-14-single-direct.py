"""Syntax and visibility controls for the no-direct-operand theorem.

Compute finite types by equality propagation in a graph, then reject
cycles. Head evaluation never uses a visibility lemma.
"""
from functools import cache
from itertools import product
from runpy import run_path

lib = run_path("notes/2026-12-14-single-gain.py")
bodies = lib["lib"]["bodies"]
spine = lib["lib"]["spine"]
family, subst = lib["family"], lib["subst"]


def typed(tree):
    # Each letter has one shared vertex. Applications create fresh result
    # vertices and constrain their operator to an ordered pair of vertices.
    parent = list(range(3))
    edges, pending = {}, []

    def visit(t):
        if isinstance(t, str):
            return "tbx".index(t)
        p, q = map(visit, t)
        new = len(parent)
        parent.append(new)
        if p in edges:
            pending.extend(zip(edges[p], (q, new)))
        else:
            edges[p] = q, new
        return new

    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a

    visit(tree)
    while pending:
        a, b = map(root, pending.pop())
        if a == b:
            continue
        parent[b] = a
        if b in edges:
            if a in edges:
                pending.extend(zip(edges[a], edges[b]))
            else:
                edges[a] = edges[b]
            del edges[b]
    remaining = {v: set(map(root, edges[v])) for v in edges}
    while remaining:
        ready = [v for v, e in remaining.items() if e.isdisjoint(remaining)]
        if not ready:
            return False
        for v in ready:
            del remaining[v]
    return True


def clean(tree):
    head, args = spine(tree)
    return (head != "t" or "t" not in args) and all(map(clean, args))


def accepts(tree, n):
    head, args = spine(tree)
    if head != "b" or n < 3 or not args or args[-1] != "t":
        return False
    middle = [a for a in args if a != "t"]
    if len(middle) != 1 or middle[0] == "x":
        return False
    a = middle[0]
    while isinstance(a, tuple) and a[0] == "t":
        a = a[1]
    return a == "x"


def census(n):
    seq = bodies(n, 1, 1)
    promised = {a for a in seq if clean(a)}
    typed_set = {a for a in seq if typed(a)}
    target = {family(m, j, n-m-j) for m in range(n)
              for j in range(1, n-m) if n >= 3}
    assert typed_set < promised
    assert target <= typed_set
    assert {a for a in seq if accepts(a, n)} == target
    print(n, len(seq), len(typed_set), len(promised), len(target))


@cache
def programs(n):
    if n == 1:
        return ["K", "U", "f"]
    return [(p, q) for k in range(1, n)
            for p, q in product(programs(k), programs(n-k))]


def bare(rule, p, args):
    stack = list(reversed(args))+["X"]
    for _ in range(64):
        while isinstance(p, tuple):
            p, z = p
            stack.append(z)
        if p == "K" and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == "U" and len(stack) >= 3:
            p = subst(rule, {"t": stack.pop(), "b": stack.pop(), "x": stack.pop()})
        else:
            return p == "X" and not stack
    return None


def visibility():
    total = hits = unknown = 0
    programs4 = [p for n in range(1, 5) for p in programs(n)]
    for j, q in product([2, 3, 4], [("t", "b"), ("t", ("t", "b")),
                                   (("t", "b"), "t"), (("t", "b"), ("t", "b"))]):
        a = "x"
        for _ in range(j):
            a = "t", a
        for rule in [(a, q), subst((a, q), dict(t="b", b="t", x="x"))]:
            for p in programs4:
                depths = set()
                for n in range(5):
                    for w in ["f", "K", "U", (("U", "K"), "U")]:
                        total += 1
                        ok = bare(rule, p, [w]*n)
                        if ok:
                            assert n > 0
                            depths.add(n)
                            hits += 1
                        elif ok is None:
                            unknown += 1
                assert len(depths) <= 1
    print("bounded head controls, bare hits, UNKNOWN", total, hits, unknown)


if __name__ == "__main__":
    print("copies, all, typed, no direct self argument, accepted with first repeated")
    for count in range(2, 7):
        census(count)
    visibility()
