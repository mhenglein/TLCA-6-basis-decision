"""E005. Nested fixed-arity calls, with separate replay of the witness trees."""
from itertools import combinations, product
import json

from projection_tables.replay import I, K, POISON, Rule, Z, app, observe


def signature(forest):
    # Inputs are Z, POISON, or (symbol, child1, ..., childN).
    arity = {}

    def visit(tree):
        if tree in (Z, POISON):
            return
        f, *args = tree
        if not isinstance(f, str) or arity.setdefault(f, len(args)) != len(args):
            raise ValueError("expected one arity per symbol")
        for a in args:
            visit(a)

    for tree in forest:
        visit(tree)
    return arity


def first(t, labels):
    """Preorder. Positive j returns child j, negative -j calls it, 0 receives."""
    if not isinstance(t, tuple):
        return None
    f = t[0]
    j = labels[f]
    if j > 0:
        return None, (), lambda _: t[j]
    if j < 0:
        u = t[-j]
        if isinstance(u, tuple) and labels[u[0]] == 0:
            args = t[1:-j] + t[1 - j:] + u[1:]
            return (f, u[0]), args, lambda h: (h, *args)
    for i in range(1, len(t)):
        found = first(t[i], labels)
        if found:
            pair, args, replace = found
            return pair, args, lambda h: t[:i] + (replace(h),) + t[i+1:]
    return None


def options(n):
    return (*range(1, n + 1), *range(-1, -n - 1, -1), 0)


def search(forest, arity, labels, table):
    for row, tree in enumerate(forest):
        found = first(tree, labels)
        if found:
            pair, args, replace = found
            h = table.get(pair, len(table))
            reduced = forest[:row] + [replace(h)] + forest[row+1:]
            if pair is None or pair in table:
                return search(reduced, arity, labels, table)
            for choice in options(len(args)):
                answer = search(reduced, arity | {h: len(args)}, labels | {h: choice},
                                table | {pair: h})
                if answer is not None:
                    return answer
            return None
    if all(t == Z for t in forest):
        return arity, labels, table
    return None


def solve(forest):
    arity = signature(forest)
    for choices in product(*(options(n) for n in arity.values())):
        history = search(forest, arity, dict(zip(arity, choices)), {})
        if history is not None:
            return history
    return None


S = Rule(3, app(0, 2, app(1, 2)))
T = Rule(2, app(1, 0))
A = Rule(3, app(2, app(0, 1)))
B = Rule(4, app(3, app(0, 1, 2)))
D = Rule(3, app(2, 0))
E = Rule(5, app(4, app(1, 3, 0, app(2, 3, 0), 0)))


def occurs(x, t):
    return (occurs(x, t[0]) or occurs(x, t[1])) if isinstance(t, tuple) else x == t


def abstract(xs, body):
    def bracket(x, t):
        if t == x:
            return I
        if not occurs(x, t):
            return app(K, t)
        return app(S, bracket(x, t[0]), bracket(x, t[1]))

    for x in reversed(xs):
        body = bracket(x, body)
    return body


def witnesses(arity, labels, table):
    receivers = [g for g in arity if labels[g] == 0]
    params = list(range(len(receivers)))
    out = {}
    for f in reversed(arity):
        xs = list(range(arity[f]))
        j = labels[f]
        if j > 0:
            out[f] = abstract(xs, xs[j-1])
        elif j == 0:
            tag = abstract(params, receivers.index(f))
            out[f] = abstract(xs + ["h"], app("h", tag, *xs))
        else:
            v = xs[:-j - 1] + xs[-j:]
            choices = [app(out[table[f, g]], *v) if (f, g) in table else I
                       for g in receivers]
            cont = abstract(["p"], app("p", *choices))
            out[f] = abstract(xs, app(xs[-j - 1], cont))
    return out


def star(f, *args):
    for arg in args:
        f = app(f, arg, I)
    return f


def code(t, literals=None):
    if isinstance(t, tuple):
        return star(code(t[0], literals), code(t[1], literals))
    if t == S:
        return app(A, app(B, app(E, I)))
    if t == K:
        return app(A, D)
    if t == I:
        return app(A, I)
    if literals and t in literals:
        return literals[t]
    raise ValueError("unexpected free variable or primitive")


def check(forest, expected):
    result = solve(forest)
    if (result is not None) != expected:
        raise ValueError(("wrong decision", forest))
    if result is None:
        return
    values = witnesses(*result)
    marked = {f: code(v) for f, v in values.items() if isinstance(f, str)}

    def evaluate(t, ops, apply):
        if t == Z:
            return Z
        if t == POISON:
            return app(Z, Z)
        return apply(ops[t[0]], *(evaluate(u, ops, apply) for u in t[1:]))

    for t in forest:
        for ops, apply in [(values, app), (marked, star)]:
            # No contraction from search() is available to this reducer.
            if not observe(evaluate(t, ops, apply)):
                raise ValueError(("failed witness", forest, t, apply.__name__))


def forced():
    # Direct truth tables on every pair of depth-at-most-two binary trees.
    def value(t, assignment):
        while isinstance(t, tuple):
            t = t[assignment[t[0]]]
        return t == Z

    def grow(children):
        return [Z, POISON, *product("XY", children, children)]

    trees = grow(grow([Z, POISON]))
    choices = [dict(zip("XY", c)) for c in product([1, 2], repeat=2)]
    yes = total = 0
    for rows in combinations(trees, 2):
        want = any(all(value(t, c) for t in rows) for c in choices)
        check([("X", Z, Z), ("Y", Z, Z), *rows], want)
        total += 1
        yes += want
    return total, yes


def mixed():
    try:
        signature([("X", Z), ("X",)])
    except ValueError:
        pass
    else:
        raise ValueError("mixed arities accepted")
    # Raw b K c v w, implemented by repeated applications of R under star.
    body = "b"
    for arg in ["k", "c", "v", "w"]:
        body = app("r", body, arg)
    u = code(abstract(["b", "v", "w"], body),
             {"r": app(A, A), "k": K, "c": app(K, app(K, I))})
    bad = app(Z, Z)
    if not all(map(observe, [star(K, Z), star(T, Z), star(u, K, Z, bad),
                             star(u, T, bad, Z)])):
        raise ValueError("failed mixed-arity control")
    if observe(star(u, K, bad, Z)) or observe(star(u, T, Z, bad)):
        raise ValueError("failed swapped controls")


def main():
    p = POISON
    left, right = ("G", Z, p), ("G", p, Z)
    controls = [
        ([("F", ("M",), Z, p), ("F", ("N",), p, Z)], True),
        ([("F", ("M",), Z, p), ("F", ("M",), p, Z)], False),
        ([("F", ("G", ("M",), Z, p)), ("F", ("G", ("N",), p, Z)),
          ("L", ("G", ("N",), Z, p)), ("L", ("G", ("M",), p, Z))], True),
        ([], True), ([Z], True), ([p], False), ([("N",)], False),
        ([("V", ("N",), Z)], True), ([("F", left), right], False),
        ([("F", left), ("L", right)], True),
        ([("F", left), ("F", right)], False),
        ([("F", left), ("L", right), ("F", left)], True),
        ([("F", p, left), ("L", p, right)], True),
        ([("F", ("G", ("H", Z, p), p)), ("L", ("G", ("H", p, Z), p))], True),
        ([("F", ("G", ("H", Z, p), p)), ("F", ("G", ("H", p, Z), p))], False),
    ]
    for forest, expected in controls:
        check(forest, expected)
    mixed()
    total, yes = forced()
    print(json.dumps(dict(status="PASS", summary="direct and marked rule replay",
                          projection_pairs=total, accepted=yes, rejected=total-yes,
                          controls=len(controls), mixed_positive=4, mixed_negative=2)))


if __name__ == "__main__":
    try:
        main()
    except TimeoutError as error:
        print(json.dumps(dict(status="UNKNOWN", summary=str(error))))
