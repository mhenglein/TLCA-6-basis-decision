"""Verify the literal K,U program at the one-one boundary."""
from runpy import run_path

lib = run_path("notes/2026-12-14-single-gain.py")
family, trace, K, U, pad = (lib[k] for k in ("family", "trace", "K", "U", "pad"))


def even(m):
    assert m >= 2 and m % 2 == 0

    def W(a, b):
        return (U, a), pad(b, m)

    n, d = 2*m+3, 3*m+2
    if m == 2:
        n = 11
        f = W(W(K, (U, pad(K, 3))), (U, pad(U, 16)))
    else:
        c = pad(U, 5*m+3)
        f = W(K, (U, c))
    g = U, pad(K, n-1)
    p = K
    for op in reversed([g]+[K]*d+[U]+[K]*m+[(U, f), U]):
        p = W(op, p)
    rule = family(m, 1, 1)
    count = trace(rule, p, m+4, m+2)
    for _ in range(m+4):
        p = W(K, p)
    return count, trace(rule, p, 2, 0)


if __name__ == "__main__":
    print("m, steps to gain two, steps to the bare name after filling")
    for m in range(2, 27, 2):
        print(m, *even(m))
