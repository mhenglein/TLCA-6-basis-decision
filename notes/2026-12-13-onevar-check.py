"""Check the changed right branch and count expanded leaves using a shared DAG.

Use the existing evaluator for the six-argument head and the common selector.
Only the outer gate and its seven nested switches are unfolded in head tests.
This is a regression check, not the proof of the universal statement.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    old = runpy.run_path(str(Path(__file__).with_name("2026-12-13-packed-check.py")))
app, power, index, macro, stage, switch, arm, normal = (
    old[k] for k in "app power index macro stage switch arm normal".split()
)


def altered(t, b, h, check):
    s = switch(t)
    left = arm(app(t, app(t, t)), b, h)

    def select(right):
        return app(s, app(s, left), right, s)

    d = h
    for _ in range(7):
        d = select(d)
    return select(check(app(b, b, b, b, b), app(b, app(b, b)), d))


def unexpanded(t, b, h):
    return altered(t, b, h, lambda k, c, d: app("J", k, c, d))


# Old head calls look up the new body on every saturation of U.
normal.__globals__["body"] = unexpanded
normal.__globals__["memo"].clear()
payload = old["pair"]("U", old["pair"]("f", "g"))
code = app("U", "K", payload)
assert normal(app(code, code)) == index("K", 4)
assert normal(app(code, code, code, code, code)) == "K"
assert normal(app(code, app(code, code))) == payload
assert normal(app("U", app("K", "K"), code, "x")) == app("J", "K", payload, "x")
assert normal(app(old["pair"]("a", "b"), index("K", 2))) == "a"
assert normal(app(old["pair"]("a", "b"), index("K", 3))) == "b"


def checker(m, k, c, d):
    l, r, cap = (index(k, j) for j in (2, 3, 5))
    op, f, g = app(c, l), app(c, r, l), app(c, r, r)
    nodes = {"K": stage(op, k, 1, op), "S": stage(op, k, 3, op)}

    def compile_sk(u):
        if isinstance(u, str):
            return nodes[u]
        return app(compile_sk(u[0]), compile_sk(u[1]), cap)

    mk = compile_sk((m, "K"))

    def call(a, b, h):
        return app(macro(op, k, a), b, h)

    tests = [
        lambda x: call((x, x), (x, x), power(k, 6, x)),
        lambda x: app(k, x, (x, x)),
        lambda x: call(x, (x, x), l),
        lambda x: call((x, x), x, r),
        lambda x: app(mk, x, cap),
    ]
    for test in tests:
        d = power_context(test, d)
    d = app(f, d, app(g, d))
    for test in reversed(tests):
        d = power_context(test, d)
    return d


def power_context(test, arg):
    for _ in range(7):
        arg = test(arg)
    return arg


def count(tree):
    memo = {}

    def visit(t):
        if isinstance(t, str):
            return tuple(int(t == name) for name in "tbx")
        if id(t) not in memo:
            memo[id(t)] = tuple(a+b for a, b in zip(visit(t[0]), visit(t[1])))
        return memo[id(t)]
    return visit(tree)


def counts(m):
    return count(altered("t", "b", "x", lambda k, c, d: checker(m, k, c, d)))


if __name__ == "__main__":
    # A second arithmetic derivation uses just the occurrence counts of
    # the five holes and the unmodified evaluator, without unfolding J.
    n = 2 * 135**14
    assert count(old["step"]("t", "b", "x")) == (43, 5, 161)
    assert count(arm(app("t", app("t", "t")), "b", "x")) == (243, 7, 823)
    assert count(switch("t")) == (10, 0, 0)
    fixed = ((7*n+1)*273, (7*n+1)*823+n)
    n0 = app("K", app("S", "K", "K"))
    n1 = app("S", app("S", app("K", "S"), "K"), n0)
    for name, program in [("K", "K"), ("S", "S"), ("0", n0), ("1", n1)]:
        values = counts(program)
        print(name, values)
        assert values[::2] == fixed
    assert counts(n1)[1] > counts(n0)[1] > counts("K")[1]
