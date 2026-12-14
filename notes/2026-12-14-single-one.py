"""Literal K,U controls for the one-leading gain criterion.
Evaluate the displayed programs at d>r with no extra projection rules.
The cap applies to each head computation. Hitting it is UNKNOWN.
"""
from functools import lru_cache
from runpy import run_path

lib = run_path("notes/2026-12-14-single-ending.py")
K, U, X, F, G = "KUXFG"
rule, expose, word = (lib[k] for k in ("rule", "expose", "word"))


def pad(n, x):
    assert n >= 0
    return lib["lib"]["pad"](x, n)


def check(w, r):
    row = rule(1, r, w)
    J, D = w.count("L"), w.count("D")
    M = 1+r
    C = J*M+D
    d = J-D
    q = d-r
    assert q > 0 and D > 0
    assert all(2*w[:i].count("L") >= i for i in range(len(w)+1))
    end = w.rfind("DD")+2 if "DD" in w else 0
    layers = w[end:].replace("LD", "B").replace("L", "A")
    assert layers.startswith("A") and "D" not in layers
    steps = 0

    def head(p, args):
        nonlocal steps
        res = expose(row, p, args, limit=5_000_000)
        if res is None:
            raise RuntimeError(("UNKNOWN", w, r))
        v, s, n = res
        steps += n
        return v, s

    def read(p, args, target):
        v, s = head(p, args)
        if isinstance(target, tuple):
            assert v == target[0] and len(s) == 1
            read(s[0], [], target[1])
        else:
            assert v == target and not s

    y, st = head(word(U, w[:end], X), [])
    assert y == X
    t = len(st)
    marks = []
    g = 0
    last = None
    u = word(U, w[:end], X)
    for i, layer in enumerate(layers):
        if layer == "A":
            last = None
            marks.append(M)
            u = U, u
        else:
            last = (C if last is None else J*last+D)+M+r
            marks.append(last-1)
            u = ((U, u), U)
            v, s = head(u, [F])
            assert v == F and len(s) == last
        if i:
            g += M-1-int(layer == "A")
    small = C+g-2+t+r
    base = C+M+r

    def W(a, b):
        return ((U, a), (K, b))

    def chain(seq, b):
        for a in reversed(seq):
            b = W(a, b)
        return b

    def pair(i):
        p = K if i == 0 else pad(M, (U, K))
        for b in marks[1:]:
            p = pad(b, (U, p))
        return [U, (U, p)]

    seed = W((U, K), (U, K))
    for i in (0, 1):
        v, st = head(chain(pair(i), seed), [X, F])
        assert v == X and len(st) == base+small+i+2*r+1 and st[-1] == F

    @lru_cache(None)
    def E(h):
        assert h >= 0
        size = base+(q-1)*(small+2*r)+h
        longer = (-size) % q
        seq = [K]*((size+longer)//q)
        for i in range(q-1):
            seq.extend(pair(i < longer))
        return chain(seq, seed)

    def pack(j, b):
        return chain([E(D+j)]+[E(0)]*(J-1), b)

    def delay(l, b):
        if w[-1] == "L":
            seq = [E(M+D)]+[E(0)]*(J-2)+[(U, b)]
            return chain(seq, E(J*r+l-1))
        size = C-1+(d-1)*small
        longer = (-size) % d
        seq = [K]*((size+longer)//d)
        for i in range(d-1):
            seq.extend(pair(i < longer))
        seq.append((U, b))
        return chain(seq, E(len(seq)*r+l))

    def count(i):
        return r if i == len(layers) else J*r

    def feed(i, p):
        return W(U, p) if i == len(layers) else pack(0, peel(i, 0, p))

    def peel(i, l, p):
        j = count(i+1)+l-int(layers[i] == "A")
        return feed(i+1, delay(j, pad(marks[i], p)))

    def repeat(l, p):
        for _ in range(J-1):
            p = peel(0, 0, p)
        return pack(t, peel(0, J*r+l, p))

    def wrap(p):
        end = feed(1, repeat(count(1), p))
        for _ in range(J-2):
            end = peel(0, 0, end)
        return pack(t, peel(0, J*r, end))

    for l in (0, 1, 4):
        args = [X]+list(range(l))
        read(E(l), args, X)
        read(delay(l, F), args, (X, F))
        read(repeat(l, F), args, (F, X))
    read(wrap(F), [X], (F, (U, X)))
    a = delay(0, pad(M, repeat(J+D-2, G)))
    before = steps
    read(wrap(W(a, repeat(r, F))), [X], (F, (G, X)))
    print(w, r, d, layers, t, g, small, steps, steps-before, flush=True)


if __name__ == "__main__":
    print("word r d layers t g small total-steps composition-steps")
    for w, r in (("LLLD", 1), ("LLDL", 1), ("LLLDLD", 1), ("LLDLLD", 1),
                 ("LLLDDL", 1), ("LLDDLL", 1), ("LLLDDLLD", 1), ("LLDDLLDL", 1),
                 ("LLLLD", 2), ("LLLDLL", 2), ("LDLLLLDDL", 2)):
        check(w, r)
