"""Independent head evaluation for the conditional C073 sufficiency.

The only special constants are projections E_h, represented by integers.
E_h x rewrites to [h]x. Thus each sample is conditional on the projections.
K padding is literal except when an E_h can immediately consume its inputs.
The head cap applies separately to each observation. A cap gives UNKNOWN.
"""

if not __debug__:
    raise RuntimeError("run with assertions enabled")

K, U, X, F, G = "KUXFG"


class Unknown(Exception):
    pass


def pad(i, t):
    assert 0 <= i
    for _ in range(i):
        t = K, t
    return t


def chain(coeffs, receiver):
    for c in reversed(coeffs):
        receiver = (U, c), receiver
    return receiver


def check(w, r, cap=2_000_000):
    def rho(a, x, word=w):
        for c in word:
            x = (a, x) if c == "L" else (x, a)
        return x

    total = projections = 0

    def head(f, args=()):
        nonlocal total, projections
        stack = list(reversed(args))
        for step in range(cap):
            while type(f) is tuple:
                f, y = f
                stack.append(y)
            if f == U and len(stack) >= 3:
                a, f, x = stack.pop(), stack.pop(), stack.pop()
                stack.extend([a] * r)
                stack.append(rho(a, x))
            elif f == K and len(stack) >= 2:
                f = stack.pop()
                stack.pop()
            elif type(f) is int and stack:
                n, f = f, stack.pop()
                assert n >= 0
                projections += 1
                if n > len(stack):
                    f = pad(n - len(stack), f)
                    stack.clear()
                elif n:
                    del stack[-n:]
            else:
                total += step
                return f, list(reversed(stack))
        raise Unknown

    def see(f, args, atom, n):
        h, slots = head(f, args)
        assert h == atom and len(slots) == n, (w, r, h, len(slots), atom, n)
        return slots

    def bare(f, x):
        see(f, [], x, 0)

    J, D = w.count("L"), w.count("D")
    d, C, M = J - D, J * r + D, J * r
    assert r >= 2 and d > 0 and D and not w.endswith("DD")
    assert all(w[:i].count("L") >= w[:i].count("D") for i in range(len(w)))
    cut = w.rindex("DD") + 2 if "DD" in w else 0
    prefix = w[:cut]
    layers = w[cut:].replace("LD", "B").replace("L", "A")
    assert layers[0] == "A" and set(layers) <= set("AB")
    left = w.endswith("L")
    lam = 1 if left else 2
    h, slots = head(rho(U, X, prefix))
    assert h == X
    t = len(slots)
    q, gain = [r], 0
    for c in layers[1:]:
        if c == "A":
            q.append(r)
            gain += r - 2
        else:
            q.append((J + 1) * q[-1] + D + lam + 2 * r - 2)
            gain += 2 if r == 2 else r - 1
    small = C + gain - 3 + t

    def phase(j):
        p = pad(r - j, K)
        for k, c in enumerate(layers[1:], 1):
            if c == "B" and r == 2:
                p = pad(J * q[k - 1] + D + lam, p)
            else:
                p = pad(r if c == "A" else q[k] - 1, (U, pad(lam, p)))
        return [U, (U, pad(lam, p))]

    for j in [0, 1]:
        y = X
        for a in phase(j):
            y = rho(a, y)
        see(y, ["z"] * left, X, small + j + left)

    def delay(l, a):
        if left:
            return chain([r + D] + [0] * (J - 2) + [(U, a)], M + l - 1)
        i = (-C + 1 - (d - 1) * small) % d
        coeffs = [K] * ((C - 1 + (d - 1) * small + i) // d)
        for j in range(d - 1):
            coeffs += phase(int(j < i))
        coeffs.append((U, a))
        return chain(coeffs, r * len(coeffs) + l)

    def select(k, b, p):
        # Return the input selector and the number of additional slots.
        if k == 0:
            assert b == 0
            return pad(r, p), 1
        if layers[k] == "A":
            a, j = select(k - 1, 0, p)
            return pad(r, delay(b, a)), b + j + 1
        if r >= 3:
            a, j = select(k - 1, 0, p)
            return pad(q[k] - 1, delay(b, a)), b + j
        if k > 1:
            a, j = select(k - 1, b + 2, p)
            return pad(J * q[k - 1] + D + lam, a), j - 2
        if not left:
            return pad(C, delay(b + 3, pad(r, p))), J * (b + 2) - D - 2
        assert prefix.endswith("DD")
        i = prefix.count("L") * r + prefix.count("D") - 1
        j = C - i
        return pad(i, delay(j + 3 + b, pad(r, p))), b

    def package(i, p):
        return chain([D + i] + [0] * (J - 1), p)

    def spare(n, p):
        for _ in range(n):
            p = package(0, p)
        return p

    k = len(layers) - 1
    sel, i = select(k, 0, F)
    bare(see(rho(U, X, w[cut:]), [sel] + ["z"] * i, F, 1)[0], X)

    def bottom(l, p):
        a, e = select(k, 0, p)
        assert e == i
        return spare(i, chain([U], delay(r + i * M + l - i, a)))

    def recover(l, p, inner=False):
        if inner:
            z = J * (i * M + 1) + D - 1
            a, e = select(k, 0, recover(z - i, G))
            assert e == i
            f = spare(i, delay(0, a))
            p = chain([f], recover(r, p))
            p = chain([U], recover(r, p))
        for _ in range(J - 1 - inner):
            p = bottom(0, p)
        p = bottom(l + M, p)
        return package(t, p)

    for l in [0, 3]:
        args = [X] + ["z"] * l
        bare(see(delay(l, F), args, X, 1)[0], F)
        see(see(bottom(l, F), args, F, 1)[0], [], X, t)
        bare(see(recover(l, F), args, F, 1)[0], X)
        y = see(recover(l, F, True), args, F, 1)[0]
        bare(see(y, [], G, 1)[0], X)
    print(w, r, layers, t, small, i, total, projections, "PASS")


if __name__ == "__main__":
    print("word r layers t small selector_spares contractions projections result")
    for w, r in [("LLD", 2), ("LLDLD", 2), ("LLLD", 2), ("LLLDL", 2),
                 ("LLDDL", 2), ("LLDDLLDL", 2), ("LLDDLLDLDL", 2),
                 ("LLDLLD", 3), ("LLDL", 3), ("LLDLDL", 4)]:
        try:
            check(w, r)
        except Unknown:
            print(w, r, "UNKNOWN")
