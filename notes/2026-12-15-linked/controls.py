"""Check strict storage along head paths, without evaluating inside an operand."""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")

base = run_path(str(Path(__file__).resolve().parents[1] / "2026-12-14-single-event.py"))
seed, mixed, middle, negative, trace, pad = (
    base[key] for key in ("seed", "mixed", "middle", "negative", "trace", "pad")
)
K, U, X, F = "KUXF"


class Forest:
    """A node number represents a syntax tree, never a reduction class."""

    def __init__(self):
        self.trees = []
        self.ids = {}

    def app(self, left, right):
        pair = (left, right)
        if pair not in self.ids:
            self.ids[pair] = len(self.trees)
            self.trees.append(pair)
        return self.ids[pair]

    def load(self, tree):
        if isinstance(tree, str):
            return tree
        return self.app(self.load(tree[0]), self.load(tree[1]))

    def check(self, tree, triple, limit=2000):
        t = self.load(tree)
        q = self.app(t, t)
        p = self.app(t, q) if triple else q
        contains, miss = [], None
        for cost in range(limit+1):
            while len(contains) < len(self.trees):
                a, b = self.trees[len(contains)]
                contains.append(a == t or b == t or
                                (type(a) is int and contains[a]) or
                                (type(b) is int and contains[b]))
            if miss is None and not (type(p) is int and contains[p]):
                miss = cost
            head, stack = p, []
            while type(head) is int:
                head, z = self.trees[head]
                stack.append(z)
            if head == K and len(stack) >= 2:
                p = stack.pop()
                stack.pop()
            elif head == U and len(stack) >= 3:
                a, b, z = stack.pop(), stack.pop(), stack.pop()
                p = self.app(self.app(b, self.app(a, z)), self.app(z, self.app(z, z)))
            else:
                u = self.app(U, q if triple else t)
                target = self.app(u, self.app(u, u))
                return cost, miss, "t" if p == t else (
                    ("R(U Q(t))" if triple else "R(U t)") if p == target else "other")
            for z in reversed(stack):
                p = self.app(p, z)
        raise TimeoutError("UNKNOWN at the path limit")


def check(label, t, stack, mark, expect):
    left = Forest().check(t, False)
    right = Forest().check(t, True)
    actual, extra, cost = trace(t, stack, 500000)
    assert extra == 0 and actual == mark, (label, actual, extra, cost)
    assert (left, right) == expect, (label, left, right)
    print(label, left, right, actual, cost)


if __name__ == "__main__":
    print("name Q and R (head calls, first missing strict subtree or None, endpoint), origin and calls")
    check("seed", seed(X), [pad(7)], "!R/1/1", ((65, 65, 't'), (195, 195, 't')))
    check("mixed", mixed(X), [F, pad(7)], "!M/1/2", ((710, 710, 'other'), (833, None, 'other')))
    check("middle", middle(X, 11), [K, pad(7)], "!M/1/2", ((93, 93, 'other'), (170, None, 'other')))
    for first in (False, True):
        n = 18
        expect = (176, 398) if first else (102, 255)
        check(f"loss-{int(first)}", negative(X, n, first), [pad(6), pad(7)],
              "!R/3/3" if first else "!R/2/3",
              ((expect[0], None, 'R(U t)'), (expect[1], None, 'R(U Q(t))')))
    # K and U are inert as sources of X. This X comes from the stack.
    assert trace(K, [K, K, X, K], 20) == (X, 0, 3)
    print("K gains 1+1 but X is external")
