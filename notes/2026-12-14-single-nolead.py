"""Direct symbolic runs of the 10r-stage variant used in SingleNoLead."""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-powers.py")
print("J r inputs residual gain distinct_application_nodes whole_steps")
for j, r in [(1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 4), (4, 2)]:
    p, n, k = lib["zero"](j, r, 10*r)
    assert n == 10*j*r+6 - (j*r+3*r+(2*j-2)*(r-2)) - r
    assert k == j*r+1 and n-k > r
    nodes = lib["check_closed"](p)
    steps = lib["run"](lib["family"](0, j, r), p, n, k)
    print(j, r, n, k, n-k, nodes, steps)
