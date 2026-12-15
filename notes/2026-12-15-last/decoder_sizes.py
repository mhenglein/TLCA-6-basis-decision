"""Check the decoder table by literal bracket abstraction, independent of Lean.

Run with Python 3.12. The leaves below are compiled constants, which remain
atomic while the next definition is abstracted. At each completed definition
fold its fixed SK tree with the two recurrences from the article.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Size:
    leaves: int
    depth: int


def ap(f, *args):
    for arg in args:
        f = (f, arg)
    return f


def measure(tree):
    if isinstance(tree, Size):
        return tree
    left, right = map(measure, tree)
    return Size(left.leaves + right.leaves + 132,
                max(15, left.depth + 14, right.depth + 12))


K, S = Size(67, 9), Size(69, 10)
I = measure(ap(S, K, K))
B = measure(ap(S, (K, S), K))


def abstract(var, tree):
    if tree == var:
        return I
    if isinstance(tree, tuple):
        left, right = tree
        return ap(S, abstract(var, left), abstract(var, right))
    return (K, tree)


def compile_term(args, body):
    for arg in reversed(args):
        body = abstract(arg, body)
    return measure(body)


def fix(f):
    a = measure(ap(S, (K, f), ap(S, I, I)))
    return measure((a, a))


def main():
    p, a, b, r, e, o, x, c = "pabreoxc"
    nu = compile_term("pab", (b, p))
    h2 = compile_term("reox", ap(r, x, ap(B, e, nu), ap(B, o, nu)))
    h1 = compile_term("reox", ap(x, (o, K), ap(h2, r, e, o)))
    h = fix(compile_term("rxeo", ap(x, (e, K), ap(h1, r, e, o))))
    g1 = compile_term("cab", ap(c, (nu, a), b))
    g2 = compile_term("rcx", ap(r, x, (g1, c)))
    g = fix(compile_term("rxc", ap(h, x, (c, K), ap(g2, r, c))))
    d3 = compile_term("rab", ap(r, a, (r, b)))
    d2 = compile_term("rx", ap(g, x, (d3, r)))
    d1 = compile_term("rx", ap(x, S, (d2, r)))
    d = fix(compile_term("rx", ap(x, K, (d1, r))))
    w = compile_term("x", ap(d, x, x))

    table = [
        ("nu", nu, Size(6865, 125)),
        ("H0", h, Size(653026, 879)),
        ("G0", g, Size(1457356, 1117)),
        ("D0", d, Size(2990824, 1417)),
        ("W0", w, Size(2992623, 1481)),
    ]
    print("Program    Depth    Leaves")
    for name, actual, expected in table:
        print(f"{name:<8} {actual.depth:7} {actual.leaves:9}")
        if actual != expected:
            raise ValueError((name, actual, expected))


if __name__ == "__main__":
    main()
