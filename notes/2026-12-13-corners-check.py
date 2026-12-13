"""Input enumeration and a direct path-count check, with no witness cutoff."""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path


def offsets(t, base=0):
    if isinstance(t, str):
        yield t, base
    else:
        yield from offsets(t[0], base - 1)
        yield from offsets(t[1], base + 1)


def nonincreasing(t):
    return all(d <= {"t": -1, "b": 0, "x": 1}[v] for v, d in offsets(t))


def copies(head, n):
    for _ in range(n):
        head = head, "x"
    return head


def form(order, m, n, r):
    a, b = order
    return copies((copies(a, m), copies(b, n)), r)


def last_only(t):
    return all(v != "x" for v, _ in offsets(t[0]))


def classify(t):
    earlier = position(t)
    if earlier != "unclassified":
        return earlier
    if last_only(t):
        return "last child"
    if nonincreasing(t):
        return "weight"
    raise AssertionError(t)


data = run_path(str(Path(__file__).with_name("2026-12-13-position-check.py")))
position, pool = data["position"], data["pool"]
cases = Counter(map(classify, pool))
assert cases["weight"] == cases["last child"] == cases["positive"] == 2
assert {t for t in pool if classify(t) == "positive"} == {
    (("t", "x"), ("b", "x")), (("b", "x"), ("t", "x"))
}
assert sum(cases.values()) == 60
print(dict(sorted(cases.items())))

for order, m, n, r in product(("tb", "bt"), range(8), range(1, 9), range(8)):
    body = form(order, m, n, r)
    assert nonincreasing(body) == (r > 0)
    assert last_only(body) == (m == r == 0)
    assert (position(body) == "positive") == (r == 0 and m > 0)
print("1,024 parameter choices checked")
