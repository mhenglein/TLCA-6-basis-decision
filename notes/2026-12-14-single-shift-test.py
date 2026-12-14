"""State changes for one inner block. Compare the fixed marker independently."""
from functools import cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")

static = run_path(str(Path(__file__).with_name("2026-12-14-single-table.py")))
trees = static["inner"]["trees"]
K, H, Z = "KHz"


def step(left, right):
    if left is None:
        return None
    layers, a = left
    if layers:
        return layers-1, a
    if right is None:
        return None
    q, b = right
    if a == K:
        return q+1, b
    if a == H:
        if type(b) is int and q == 0:
            return 0, b+1
        return None
    if b == K:
        return q+1, K
    if b == H:
        return 0, K
    if a+q == b:
        return (q-1, H) if q else (0, b+1)
    if q or a < b:
        return q+1, b
    if a == b+1:
        return 0, a
    return None


@cache
def run(t, j):
    if t == Z:
        return 0, j
    return step(run(t[0], j), run(t[1], j))


def good(t):
    value = run(t, 0)
    if value is None:
        return False
    d, c = value
    return d >= 2 and type(c) is int


def check():
    print("leaves blocks shift new-vs-fixed joint-positive")
    for n in range(1, 11):
        joint = fresh = count = 0
        for t in trees(n):
            fixed = static["best"](t)[0] >= 2
            shifted = good(t)
            joint += fixed or shifted
            if shifted:
                count += 1
                d, c = run(t, 0)
                for j in (1, 2, 11, 37):
                    assert run(t, j) == (d, c+j)
                if not fixed:
                    assert static["check_list"]((t,))[0] == "?"
                    fresh += 1
        print(n, len(trees(n)), count, fresh, joint)
    core = ((Z, Z), (Z, (Z, Z)))
    assert static["best"](core)[0] == 0
    for i in range(101):
        assert run(core, 0) == (i+2, 1)
        core = Z, core
    print("outer copies 0..100 PASS")
    other = (Z, static["square"](2))
    print("other five-leaf residual", run(other, 0), static["best"](other)[0])


if __name__ == "__main__":
    check()
