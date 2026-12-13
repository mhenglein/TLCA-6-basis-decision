"""E008. Contraction search for delayed trees and independent beta replay."""
from dataclasses import dataclass
from itertools import combinations, product
import json

from bare import I, K, P, Z, ap, bind, check, projection, skip


@dataclass(frozen=True)
class Select:
    r: int
    j: int


@dataclass(frozen=True)
class Wait:
    steps: int
    value: object


def delay(d, t):
    if isinstance(t, Wait):
        return delay(d + t.steps, t.value)
    if isinstance(t, Select):
        return Select(t.r + d, t.j + d)
    return Wait(d, t) if d else t


def weight(t, arities):
    if t == Z or t == P:
        return 1
    if isinstance(t, Select):
        if not 1 <= t.j <= t.r:
            raise ValueError(t)
        return t.r
    if isinstance(t, Wait):
        if t.steps <= 0:
            raise ValueError(t)
        return t.steps + weight(t.value, arities)
    f, *xs = t
    if not isinstance(f, str) or arities.setdefault(f, len(xs)) != len(xs):
        raise ValueError(t)
    return 1 + sum(weight(a, arities) for a in xs)


def canonical(t):
    if isinstance(t, Wait):
        return delay(t.steps, canonical(t.value))
    if t == P or not isinstance(t, tuple):
        return t
    return (t[0], *map(canonical, t[1:]))


def options(n, cap):
    # (j, length), j = 0 for receive, length = 0 for a return.
    yield 0, 0
    for length in range(cap + 1):
        for j in range(1, n + 1):
            yield j, length


def direct(t):
    return None, 0, lambda _: t


def first(t, labels):
    if isinstance(t, Wait):
        result = first(t.value, labels)
        if result:
            key, arity, put = result
            return key, arity, lambda h: delay(t.steps, put(h))
        return None
    if not isinstance(t, tuple) or t == P:
        return None
    f = t[0]
    j, length = labels[f]
    if j:
        target = t[j]
        v = t[1:j] + t[j + 1:]
        if length == 0:
            return direct(target)
        if isinstance(target, Select):
            r, k = target.r, target.j
            if length < k:
                return direct(Select(r - length, k - length))
            return (f, target), len(v), lambda h: delay(max(0, r - length), (h, *v))
        d, y = (target.steps, target.value) if isinstance(target, Wait) else (0, target)
        if length <= d:
            return direct(delay(d - length, y))
        if isinstance(y, tuple) and y != P and labels[y[0]] == (0, 0):
            data = v + y[1:]
            return (f, d, y[0]), len(data), lambda h: (h, *data)
    for k in range(1, len(t)):
        result = first(t[k], labels)
        if result:
            key, arity, put = result
            return key, arity, lambda h: (*t[:k], put(h), *t[k + 1:])
    return None


def search(forest, cap, arities, labels, table):
    for pos, tree in enumerate(forest):
        result = first(tree, labels)
        if not result:
            continue
        key, arity, put = result
        h = table.get(key, len(table))
        new = [*forest[:pos], put(h), *forest[pos + 1:]]
        if key is None or key in table:
            return search(new, cap, arities, labels, table)
        for label in options(arity, cap):
            answer = search(new, cap, arities | {h: arity}, labels | {h: label},
                            table | {key: h})
            if answer is not None:
                return answer
        return None
    if all(t == Z for t in forest):
        return arities, labels, table
    return None


def solve(forest):
    arities = {}
    cap = 1 + sum(weight(t, arities) for t in forest)
    roots = [canonical(t) for t in forest]
    for choices in product(*(options(r, cap) for r in arities.values())):
        answer = search(roots, cap, arities, dict(zip(arities, choices)), {})
        if answer is not None:
            return answer
    return None


def witnesses(arities, labels, table):
    # Only classes used in this finite history need a handler.
    receivers = [g for g, label in labels.items() if label == (0, 0)]
    out = {}
    for f in reversed(arities):
        j, length = labels[f]
        args = [f"x{k}" for k in range(arities[f])]
        if not j:
            names = [f"g{k}" for k in range(len(receivers))]
            packet = bind(names, ap(names[receivers.index(f)], *args))
            out[f] = bind(args + ["h"], ap("h", packet, I))
            continue
        if not length:
            out[f] = projection(len(args), j)
            continue
        y = args[j - 1]
        v = args[:j - 1] + args[j:]
        choices = {}
        for key, h in table.items():
            if key[0] != f:
                continue
            c = key[1]
            if isinstance(c, Select):
                choices[c] = skip(max(0, length - c.r), ap(out[h], *v))
            elif c not in choices:
                handlers = []
                for g in receivers:
                    if (f, c, g) not in table:
                        handlers.append(I)
                        continue
                    children = [f"b{i}" for i in range(arities[g])]
                    r = ap(out[table[f, c, g]], *v, *children)
                    handlers.append(bind(children, skip(length - c - 1, r)))
                choices[c] = bind(["packet", "_"], ap("packet", *handlers))
        msg = I
        if choices:
            m = max(c.r if isinstance(c, Select) else c + 1 for c in choices)
            delta = m + 3
            probes = [projection(i * delta, i * delta) for i in range(1, m + 1)]
            slots = [I] * (m * delta)
            used = set()
            for pos, c in enumerate(choices, 1):
                i, last = (c.j, m - c.r) if isinstance(c, Select) else (c + 1, m - c + 1)
                s = i * delta - last
                if s in used or not 1 <= s <= len(slots):
                    raise ValueError(("bad slot", c))
                used.add(s)
                slots[s - 1] = skip(len(slots) - s, projection(len(choices), pos))
            msg = ap(y, *probes, *slots, *choices.values())
        out[f] = bind(args, ap(y, *([msg] * length)))
    return out


def verify(forest, expected):
    answer = solve(forest)
    if (answer is not None) != expected:
        raise ValueError(("wrong answer", forest, expected))
    if answer is None:
        return 0
    terms = witnesses(*answer)

    def instance(t):
        if t == Z or t == P:
            return t
        if isinstance(t, Select):
            return projection(t.r, t.j)
        if isinstance(t, Wait):
            u = instance(t.value)
            for _ in range(t.steps):
                u = ap(K, u)
            return u
        return ap(terms[t[0]], *map(instance, t[1:]))

    for root in forest:
        check(instance(root), True)
    return 1


def arithmetic():
    rows = [(w, d) for w in ("F", "G", "FF", "FG", "GF", "GG") for d in range(4)]

    def tree(w, d):
        t = delay(d, Z)
        for name in reversed(w):
            t = (name, t)
        return t

    total = yes = 0
    for tests in combinations(rows, 2):
        if {w[0] for w, _ in tests} != set("".join(w for w, _ in tests)):
            continue
        expected = any(all(w.count("F") * a + w.count("G") * b == d for w, d in tests)
                       for a, b in product(range(4), repeat=2))
        yes += verify([tree(*row) for row in tests], expected)
        total += 1
    return total, yes


def controls():
    a, b = ("G", Z, P), ("G", P, Z)
    q = Select(2, 1)
    cases = [
        ([], True), ([Z], True), ([P], False), ([("N",)], False),
        ([("F", delay(1, Z)), ("F", ("G", Z))], True),
        ([("U", delay(1, Z)), ("U", delay(2, Z))], False),
        ([("U", ("U", delay(1, Z)))], False),
        ([("U", ("U", delay(2, Z)))], True),
        ([("U", ("U", delay(2, Z))), ("U", delay(1, Z))], True),
        ([("F", ("N",), Z, P), ("F", ("M",), P, Z)], True),
        ([("F", a), ("F", b)], False),
        ([("F", a), ("F", delay(1, b)), ("F", a)], True),
        ([("F", q, Z, P), ("F", Select(2, 2), P, Z)], True),
        ([("F", Wait(1, q), Z, P), ("F", Select(3, 2), P, Z)], False),
        ([("F", delay(1, Z)), ("F", Select(3, 1))], False),
        ([("U", delay(1, Z)), ("U", ("F", q, Z)), ("F", delay(1, Z), P)], True),
        ([("F", delay(3, Z), P), ("F", q, Z)], True),
        ([("F", q, Z, P), ("F", a, P, Z), ("F", delay(1, b), P, P)], True),
        ([("F", Select(3, 2), Z), ("F", delay(1, Z), P)], False),
        ([("F", delay(1, Z)), ("U", ("F", Select(3, 2)), Z),
          ("U", delay(2, Z), P)], True),
        ([("F", delay(1, Z)), ("U", ("F", Select(3, 2)), Z, P),
          ("U", q, P, Z)], False),
        ([("F", delay(1, Z)), ("F", ("G", delay(2, Z)))], True),
    ]
    for rows, expected in cases:
        verify(rows, expected)
    return len(cases)


if __name__ == "__main__":
    try:
        count = controls()
        total, yes = arithmetic()
        print(json.dumps(dict(status="PASS", summary="delay search and beta replay",
                              controls=count, arithmetic=total, yes=yes, no=total - yes)))
    except TimeoutError as error:
        print(json.dumps(dict(status="UNKNOWN", summary=str(error))))
