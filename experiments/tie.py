"""E004. Literal contraction of I, K, T and the chain p p q p q."""

import json


def app(f, *args):
    for arg in args:
        f = (f, arg)
    return f


def w(a, b):
    return app("W", a, b)


def flip(a):
    return app("T", a)


def twice(a):
    return w("I", a)


def thrice(a):
    return w(a, "I")


P = flip("I")
P9 = thrice(thrice(P))
KT = w(twice(thrice(P)), twice(w("K", "T")))
KTK = w(P9, thrice(w("T", "K")))


def add_t(a):
    return w(flip(a), KT)


X = add_t(twice("K"))
KTP = w(P9, twice(w(X, P)))


def add_p(a):
    return w(flip(a), KTP)


def add_k(a):
    return w(flip(add_p(add_p(a))), KTK)


V = add_t(add_k(w("T", flip(flip("g")))))
D = add_t(w("K", flip(V)))
F = add_p(flip("f"))
G = flip(D)
H = add_t(add_k(add_k(add_k(w(F, G)))))


def observe(t, pattern="ppqpq", fuel=1000000):
    """Compute the beta normal form using only the four given rules."""
    used = 0

    def run(h, depth=0):
        nonlocal used
        pending = []
        while True:
            while isinstance(h, tuple):
                h, a = h
                pending.append(a)
            if h not in ("I", "K", "T", "W"):
                return app(h, *(run(v, depth) for v in reversed(pending)))
            arity = {"I": 1, "K": 2, "T": 2, "W": 3}[h]
            if len(pending) < arity:
                # Read back one remaining binder with a fresh variable.
                return ("lambda", run(app(h, *reversed(pending), depth), depth + 1))
            used += 1
            if used > fuel:
                raise TimeoutError("UNKNOWN at contraction limit")
            if h == "I":
                h = pending.pop()
            elif h == "K":
                h = pending.pop()
                pending.pop()
            elif h == "T":
                a, x = pending.pop(), pending.pop()
                h = app(x, a)
            else:
                table = {"p": pending.pop(), "q": pending.pop()}
                h = pending.pop()
                for letter in reversed(pattern):
                    h = app(table[letter], h)

    result = run(t)
    return result, used


def main():
    tests = [(KT, "KT"), (KTK, "KTK"), (KTP, "KTP"),
             (add_t("f"), "fT"), (add_p("f"), "fP"), (add_k("f"), "fK"),
             (V, "TTg"), (D, "KKTTg"), (H, "fg")]
    counts = {}
    for term, word in tests:
        expected = "x"
        for letter in reversed(word):
            expected = app(P if letter == "P" else letter, expected)
        result, steps = observe(app(term, "x"))
        if result != observe(expected)[0]:
            raise ValueError(("unexpected normal form", word, result))
        counts[word] = steps
    if observe(app(H, "x"))[0] != app("f", app("g", "x")):
        raise ValueError("composition failed")
    if observe(app(H, "x"), pattern="pqpq")[0] == app("f", app("g", "x")):
        raise ValueError("the deleted-p control passed")
    print(json.dumps(dict(status="PASS", summary="literal four-rule replay",
                          contractions=counts)))


if __name__ == "__main__":
    main()
