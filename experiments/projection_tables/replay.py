"""E003. Construct a strategy, replay the proper rules and check obstructions."""

import json
from dataclasses import dataclass
from itertools import combinations, product


@dataclass(frozen=True)
class Rule:
    arity: int
    body: object  # Zero-based parameter or binary application.


def app(f, *args):
    for arg in args:
        f = (f, arg)
    return f


def proj(n, j):
    if not 1 <= j <= n:
        raise ValueError((n, j))
    return Rule(n, j - 1)


I, K, F = proj(1, 1), proj(2, 1), proj(2, 2)
Z, POISON = "z", "poison"
# In a row an integer m means E(m). In a strategy it indexes a column.


def decide(rows):
    """Return a strategy or a conflicting subset of rows."""
    if not rows:
        return I, None
    for y, column in enumerate(zip(*rows)):
        if POISON in column:
            continue
        ends = {c for c in column if isinstance(c, int)}
        groups = {c: [] for c in column if isinstance(c, Rule)}
        if len(ends) > 1 or (not ends and len(groups) == 1):
            continue
        minimum = max((p.arity for p in groups), default=0)
        k = next(iter(ends), minimum)
        if k < minimum:
            continue
        if not groups:
            return app(y, *([I] * k)), None
        for r in rows:
            if r[y] in groups:
                groups[r[y]].append(r)
        children = {}
        for p, part in groups.items():
            term, obstruction = decide(part)
            if obstruction:
                return None, obstruction
            children[p] = term
        choices = []
        for n in range(1, k + 1):
            b = app(y, *(children.get(proj(n, j), I) for j in range(1, n + 1)))
            choices.append(app(proj(2 * (k - n) + 1, 1), b))
        dispatch = app(y, *([proj(k, k)] * k), *choices)
        return app(y, *([dispatch] * k)), None
    return None, rows


def compile_strategy(term, d):
    """Produce applications of the proper rules A, D, V and projections."""
    ys = list(range(3, 3 + d))
    h = 3 + d
    a = Rule(h + 1, app(h, app(1, *ys, 0, app(2, *ys, 0))))
    const = Rule(d + 2, app(d + 1, 0))

    def go(t):
        if isinstance(t, int):
            return Rule(d + 1, app(d, t))
        if isinstance(t, Rule):
            return app(const, t)
        return app(a, I, go(t[0]), go(t[1]))

    return go(term)


def instantiate(body, args):
    if isinstance(body, int):
        return args[body]
    return (instantiate(body[0], args), instantiate(body[1], args))


def observe(t):
    """Use only saturated rule contraction. No special projection rules."""
    stack = []
    for _ in range(10000):
        while isinstance(t, tuple):
            t, x = t
            stack.append(x)
        if t == Z:
            return not stack
        if not isinstance(t, Rule) or len(stack) < t.arity:
            return False
        t = instantiate(t.body, [stack.pop() for _ in range(t.arity)])
    raise TimeoutError("UNKNOWN after 10000 contractions")


def input_term(entry):
    if entry == POISON:
        return app(Z, Z)
    if isinstance(entry, int):
        return app(proj(entry + 1, 1), Z)
    return entry


def blocked(rows):
    """Enumerate head lengths through the largest requirement for each column."""
    if not rows:
        return False
    for column in zip(*rows):
        if isinstance(column[0], Rule) and all(c == column[0] for c in column):
            continue
        bound = max(c.arity if isinstance(c, Rule) else c if isinstance(c, int)
                    else 0 for c in column)
        for k in range(bound + 1):
            if all(c.arity <= k if isinstance(c, Rule) else c == k for c in column):
                return False
    return True


def check(rows, expected=None):
    t, conflict = decide(rows)
    yes = t is not None
    if expected is not None and expected != yes:
        raise ValueError(("wrong answer", rows))
    if yes:
        u = compile_strategy(t, len(rows[0]) if rows else 0)
        for r in rows:
            if not observe(app(u, *map(input_term, r), I)):
                raise ValueError(("failed strategy", rows, r))
    elif not conflict or not set(conflict) <= set(rows) or not blocked(conflict):
        raise ValueError(("bad obstruction", rows, conflict))
    return int(yes)


def main():
    entries = (0, 1, 2, I, K, F, POISON)
    row_pool = list(product(entries, repeat=2))
    total = accepted = 0
    for size in range(4):
        for rows in combinations(row_pool, size):
            accepted += check(rows)
            total += 1
    check([], True)
    check([()], False)
    check([(2,), (I,), (K,)], False)
    check([(2, POISON), (I, 0), (K, 1)], True)
    check([(0,), (1,)], False)
    check([(0, POISON), (I, 0)], False)
    check([(0,), (0,)], True)
    for k in range(1, 9):
        rows = [(k, POISON)] + [(proj(n, j), j - 1)
                                for n in range(1, k + 1) for j in range(1, n + 1)]
        check(rows, True)
    print(json.dumps(dict(status="PASS", summary="compiled terms and obstructions",
                          exhaustive=total, accepted=accepted, rejected=total - accepted,
                          controls=7, arity_sweeps=8)))


if __name__ == "__main__":
    main()
