"""One right triple. Direct grouped steps with distinct markers at each exposure."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")

K, U, X, F = "KUXF"


def pad(n, x=K):
    assert n >= 0
    for _ in range(n):
        x = K, x
    return x


def w(x, y):
    return (U, x), y


def r(x):
    return x, (x, x)


G = w(K, pad(1))
I = w(K, G)
V = w(I, G)


def table(slots, payload):
    def build(xs):
        a, b, *rest = xs
        return w((U, (K, a)), build([(K, b), *rest]) if rest else (U, pad(2, b)))
    return w(build(slots), (U, payload))


def seed(name, a=K, b=K):
    return w(K, w(V, table([pad(1), pad(16), a, b], pad(3, name))))


def mixed(name):
    p = seed(name, pad(11), pad(7))
    d = w((U, pad(4)), (U, pad(5)))
    return w((U, (K, p)), w(K, w(V, d)))


def middle(name, m):
    k = 2*m+1
    slots = [K]*m
    slots[0], slots[10] = pad(k+9), pad(k-12, seed(name))
    return table(slots, K)


def negative(name, n, first):
    q = seed(name, K, pad(n+6))
    v = pad(n+10) if first else pad(n+9, I)
    p = w(K, w(V, table([pad(1), pad(24), K, v, K, pad(8, q)], K)))
    if first:
        slots = [K]*(n+1)
        slots[3], slots[n] = pad(4*n-3), pad(2*n-2)
        b, c = table(slots, K), pad(n, I)
    else:
        b, c = table([K, K], pad(2*n)), pad(n+1)
    f = table([K, pad(3), c, K, pad(n-5, b), K, K, pad(n-8, p)], K)
    for _ in range((n-18)//2):
        f = w(f, (U, (K, K)))
    return w(U, w(I, f))


def trace(t, args, limit):
    def replace(x, label):
        if type(x) is tuple:
            return replace(x[0], label), replace(x[1], label)
        return label if x == X else x

    # L denotes the left copy. Q denotes the square of the other two.
    # Each exposure tags the stack size before that copy is inspected.
    stack, tagged = args[::-1], {}
    term, calls = ("L", "Q"), 0
    while calls < limit:
        while type(term) is tuple:
            term, x = term
            stack.append(x)
        if term == K and len(stack) >= 2:
            term = stack.pop()
            stack.pop()
        elif term == U and len(stack) >= 3:
            a, term, x = stack.pop(), stack.pop(), stack.pop()
            stack.extend((r(x), (a, x)))
        elif term == "Q":
            term = f"M/{len(stack)}", f"R/{len(stack)}"
            continue
        elif term == "L" or term.startswith(("M/", "R/")):
            tag = "!" + term + "/" + str(len(stack))
            if tag not in tagged:
                tagged[tag] = replace(t, tag)
            term = tagged[tag]
            continue
        else:
            return term, len(stack), calls
        calls += 1
    return "UNKNOWN", None, calls


def check(t, args, expected):
    mark, height, calls = trace(t, args, 1000000)
    assert mark == expected and height == 0, (mark, height, calls)
    print(len(args), mark, calls)


def small():
    # Direct terms of at most four leaves with exactly one X.
    pool = [[K, U, X]]
    for i in range(1, 4):
        pool.append([(p, q) for j in range(i) for p in pool[j] for q in pool[i-j-1]])
    stats = Counter()
    for group in pool:
        for t in group:
            if str(t).count(X) != 1:
                continue
            for n in range(5):
                for es in product([K, U, I], repeat=n):
                    mark, height, _ = trace(t, list(es), 120)
                    if height == 0 and mark.startswith("!"):
                        assert int(mark.split("/")[-1]) >= n
                        stats[mark[:2]] += 1
                    else:
                        stats["UNKNOWN" if height is None else "other"] += 1
    print("small trials", stats.total(), sorted(stats.items()))


if __name__ == "__main__":
    print("incoming, origin/square-height/copy-height, grouped calls to bare X")
    check(seed(X), [pad(7)], "!R/1/1")
    check(mixed(X), [F, pad(7)], "!M/1/2")
    for width in (11, 13, 19):
        check(middle(X, width), [K, pad(7)], "!M/1/2")
    for width in (18, 22, 26):
        check(negative(X, width, False), [pad(6), pad(7)], "!R/2/3")
        check(negative(X, width, True), [pad(6), pad(7)], "!R/3/3")
    small()
