"""Whole-rule checks of amplification and the consecutive leading shifts."""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-check.py")
put, pad, spine, subst = (lib[k] for k in ("put", "pad", "spine", "subst"))
K, U, F = "K", "U", "f"


def trace(rule, p, n, residual, supplied=0):
    # Distinct inputs make accidental selection visible.
    t = put(p, F, *(str(i) for i in range(n)))
    for steps in range(1_000_000):
        h, args = spine(t)
        if h == K and len(args) >= 2:
            t = put(args[0], *args[2:])
        elif h == U and len(args) >= 3:
            t = put(subst(rule, dict(zip("tbx", args))), *args[3:])
        elif h == "P" and supplied and args:
            t = put(pad(args[0], supplied), *args[1:])
        else:
            assert (h, len(args)) == (F, residual)
            return steps
    raise RuntimeError("No conclusion within control budget")


def family(m, j, r):
    t = "x"
    for _ in range(j):
        t = "t", t
    return put("b", *(["t"]*m), t, *(["t"]*r))


def pump(m, j, r, d, output, goal):
    rule = family(m, j, r)
    p = K if d == 1 else "P"
    supplied = d if d > 1 else 0

    def call(a, b):
        return put(U, a, pad(b, m))

    n = d + output
    g = j*d-r
    assert g > 0 and output > 0
    t = trace(rule, p, n, output, supplied)
    l = output + n*(r-1)
    b = p
    for _ in range(r*(l+goal)):
        b = call(p, b)
    i = n+(l+goal)*g
    u = trace(rule, b, r*i, l, supplied)
    for _ in range(i):
        b = call(K, b)
    depth = j*i-l
    assert depth >= goal
    v = trace(rule, b, depth, 0, supplied)
    print((m, j, r, supplied, n, output, r*i, l, depth), (t, u, v))


def lead(m):
    rule = family(m, 1, 1)
    steps = []
    for lower in (m+2, m+3):
        c = pad("P", 2*m+1-lower)
        t = put(U, U, pad((U, c), m))
        steps.append(trace(rule, t, 2, 0, supplied=lower+2))
    print(m, *steps)


if __name__ == "__main__":
    print("(m,J,R,extra depth or 0,n,k,Ri,l,depth) and three step counts")
    for case in [(0, 2, 1, 1), (2, 3, 2, 1), (1, 5, 4, 1),
                 (4, 1, 1, 3), (0, 2, 2, 2), (5, 2, 5, 3)]:
        pump(*case, 2, 5)
    print("m and steps for supplied depths m+4 and m+5 to reach depth two")
    for m in range(2, 13):
        lead(m)
