"""E001. Evaluate the two-block construction with only the elementary flip rules."""

import json

# A word is a tuple of literal letters or wrapped words. A nested tuple means L.
I, K, T, F, G = (), ("K",), ("T",), ("f",), ("g",)


def wrap(word, count=1):
    for _ in range(count):
        word = (word,)
    return word


def reduce_word(word):
    """Cancel L(A) K and L(A) T, including redexes exposed by reinserting A."""
    pending = list(reversed(word))
    out = []
    while pending:
        atom = pending.pop()
        if out and isinstance(out[-1], tuple) and atom in ("K", "T"):
            payload = out.pop()
            if atom == "T":
                pending.extend(reversed(payload))
        else:
            out.append(atom)
    return tuple(out)


def check_pair(m, n):
    def check(actual, expected, stage):
        if actual != expected:
            raise ValueError(f"wrong action at {stage} for m={m}, n={n}")

    def w(a, b):
        return reduce_word(a * m + b * n)

    r, h = m - 1, m * (n - 1)
    pop = wrap(I)

    def prepare(x, b):
        q, u = 0, I
        while q % r or m * q // r - 1 < b:
            u = w(u, K)
            q = m * q + n
        u = w(u, x)
        for i in range(m * q // r - 1):
            u = w(wrap(u, n - 1 if i < b else n), T)
        check(u, reduce_word(K * r + x * n + T * b), "prefix and suffix")
        return u

    s, a = 1, 1
    pops, flips = pop, T
    while n * s < 2 * h:
        pops, s = w(I, pops), s * n
    while m * a < 2 * n * s:
        flips, a = w(flips, I), a * m
    x, head = w(flips, pops), prepare(I, 1)
    d = n * m * a - (n - 1) * n * s

    def append_suffix(c):
        special = prepare(x, n * s - c)
        e = d - 1 + (n - 1) * (d + r - c)

        def append(u):
            u = w(wrap(u), special)
            for _ in range(2):
                u = w(wrap(u), head)
            return u

        return append, e

    last, extra = append_suffix(2 * h - 1)

    def append_t(u):
        return last(wrap(u, extra))

    check(append_t(F), ("f", "T"), "append T")
    zz = (K * r + T) * (2 * (n - 1))
    c = [i for i, letter in enumerate(zz) if letter == "K"][-(n - 1)]
    suffix, e = append_suffix(c)
    j = e + 2

    def left(u, v, omit_last=False):
        result = suffix(w(u, wrap(v, j)))
        for _ in range(j - 1 - int(omit_last)):
            result = append_t(result)
        return result

    check(left(F, G), F * m + G, "one right copy")
    check(left(F, G, omit_last=True), F * m + wrap(G), "missing final T")

    def prepend_t(u):
        return left(pop, left(wrap(left(K, K)), left(T, u)))

    def prepend_k(u):
        return left(wrap(left(K, I)), prepend_t(u))

    check(prepend_t(G), ("T", "g"), "prepend T")
    check(prepend_k(G), ("K", "g"), "prepend K")
    result = prepend_t(G)
    for _ in range(r):
        result = prepend_k(result)
    check(left(wrap(F), result), ("f", "g"), "composition")
    return {"m": m, "n": n, "c": c, "e": e}


if __name__ == "__main__":
    pairs = [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]
    cases = [check_pair(m, n) for m, n in pairs]
    print(json.dumps({"status": "PASS", "summary": "Five compositions and five missing-T controls",
                      "cases": cases}))
