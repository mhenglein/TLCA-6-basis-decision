"""Direct symbolic runs with the exact coefficients and padding of SinglePaired."""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-powers.py")
print("m J r phases inputs residual gain distinct_application_nodes whole_steps")
for m, j, r in [(1, 1, 2), (1, 1, 4), (2, 1, 4), (4, 1, 3), (1, 2, 4),
                (2, 2, 2), (3, 2, 2), (4, 2, 3), (1, 3, 4), (2, 3, 5)]:
    p, n, k = lib["positive"](m, j, r, formal=True)
    phases = j if r % j else 0
    total = m+r
    stages = len(lib["adjust"](total, j, r))
    d = 10*total + 20 + (r*(stages+3)) % 2
    assert (r*(d+stages+3)) % 2 == 0
    assert n == j*d + 8 - (2*r+3*total+(2*j-2)*(total-2)) - r
    assert k == j*total+1 and n-k > r
    nodes = lib["check_closed"](p)
    steps = lib["run"](lib["family"](m, j, r), p, n, k)
    print(m, j, r, phases, n, k, n-k, nodes, steps)
