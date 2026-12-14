"""Independent symbolic head reductions and literal K,U controls.

Run with assertions enabled after building FrontierResearch.SingleSymbolBound.
The Python head reducer never calls Lean to choose a projection.
"""
from functools import cache
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")

K, U, X, T, STAR, END = "KUXt*!"
CAP = 1800000


def ap(p, *xs):
    for x in xs:
        p = p, x
    return p


def pad(n, x):
    for _ in range(n):
        x = K, x
    return x


def W(p, q):
    return ap(U, p, q)


def tree(t, z):
    if t == T:
        return z
    return tree(t[0], z), tree(t[1], z)


def show(t):
    if type(t) is not tuple:
        return str(t)
    return "(" + show(t[0]) + show(t[1]) + ")"


@cache
def trees(n):
    if n == 1:
        return [T]
    return [(a, b) for i in range(1, n) for a in trees(i) for b in trees(n - i)]


def weight(r):
    n = 0
    while type(r) is tuple:
        r, first = r
        n += 1
    return 4 + n + (weight(first) if n else 0)


def odd(r, parity=False):
    if r == T:
        return parity
    return odd(r[0], not parity) or odd(r[1], not parity)


def symbolic(r, w):
    """Return the number of K's on the marker, or -1 at any other head."""
    a = pad(w, K)
    p, stack, h = r, [], 0
    while True:
        while type(p) is tuple:
            p, x = p
            stack.append(x)
        if p == K and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == K and stack:
            p = stack.pop()
            h += 1
        elif p == T and stack:
            p = stack.pop()
            stack.extend([STAR] * 4)
            stack.append(a)
        else:
            return h if p == T else -1


def compare():
    src = """
import FrontierResearch.SingleSymbolBound
open FrontierResearch SingleShape SingleSymbol SingleFactor
def trees : Nat → List (List Block)
  | 0 => [[dot]]
  | n+1 =>
    let a := trees n
    a ++ [(a.zip a.reverse).flatMap fun p =>
      p.1.flatMap fun s => p.2.map fun t => Body.fork s t]
#eval show IO Unit from do
  for a in trees 8 do
    for r in a do
      let xs := (List.range (weight r + 2)).map fun w =>
        match height (value w r) with
        | some h => toString h
        | none => "-1"
      IO.println ((if test r then "1 " else "0 ") ++ String.intercalate " " xs)
"""
    result = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=src,
                 capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stderr + result.stdout[:1000])
    lines = iter(result.stdout.splitlines())
    total = 0
    print("leaves trees odd accepts heights")
    for n in range(1, 10):
        count = hits = allowed = 0
        for r in trees(n):
            ans, *hs = map(int, next(lines).split())
            expect = [symbolic(r, w) for w in range(weight(r) + 2)]
            assert hs == expect and ans == (max(expect) > 0), (show(r), ans, hs, expect)
            assert not ans or odd(r)
            assert max(expect[-2:]) <= 0
            hits += ans
            allowed += odd(r)
            count += len(hs)
        print(n, len(trees(n)), allowed, hits, count)
        total += count
    assert next(lines, None) is None
    print("PASS", total, "weight comparisons")


def head(r, p, *args):
    """Only whole K,U contractions at head. Each pending operand stays literal."""
    stack = list(reversed(args))
    for n in range(CAP):
        while type(p) is tuple:
            p, x = p
            stack.append(x)
        if p == K and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == U and len(stack) >= 3:
            a, p, z = stack.pop(), stack.pop(), stack.pop()
            stack.extend([tree(r, z), (a, z)])
        else:
            return p, stack[::-1], n
    raise TimeoutError(CAP)


def leaves(t):
    if type(t) is tuple:
        return leaves(t[0]) + leaves(t[1])
    assert t in (K, U)
    return 1


def recycle(r, w, h):
    def send(n, p):
        for _ in range(n):
            p = W(K, p)
        return p

    L = W((U, (K, pad(w, K))), (U, (K, K)))
    G = W(K, (K, K))
    i = h - 1
    p = send(i, W(U, W((U, L), G)))
    while i < 4:
        p = send(h, W(p, G))
        i += h
    d = i - 2
    a = W(p, (U, pad(4, K)))
    sizes = []
    for stack in [["F"] * d, list(range(d)) + [END]]:
        x, out, n = head(r, a, X, *stack)
        assert x == X and out == stack[d:], (show(r), w, h, x, len(out), n)
        sizes.append(n)
    print(show(r), w, h, d, leaves(a), *sizes)
    if r == ((T, T), T):
        print("D =", show(a))


def cross():
    """Separate construction for the left triple, including open composition."""
    r = ((T, T), T)
    L = W((U, (K, pad(9, K))), (U, (K, pad(8, K))))
    G = W(K, (K, K))
    P = W(U, W((U, L), G))
    Q = W(K, W(P, G))
    D = W(Q, G)

    def post(f):
        return W(f, G)

    def compose(f, g):
        return post(post(W(g, post(W(f, D)))))

    H = compose(K, K)
    x, out, n = head(r, H, X, "f1", "f2", END)
    assert x == X and out == [END]
    y, out, m = head(r, compose("f", "g"), X, END)
    assert y == "f" and out == [("g", X), END]
    print("cross", leaves(H), n, m)
    for a, expected in [(D, []), (W(P, G), [tree(r, pad(3, K))])]:
        x, out, n = head(r, a, X, "F", pad(3, K))
        assert x == X and out == expected
        y, args, m = head(r, a, X, "F", "F")
        assert y == "F"
        print("surplus replacement", x, len(out), n, y, len(args), m)


if __name__ == "__main__":
    compare()
    print("R weight height depth leaves exact surplus")
    cases = [r for n in range(3, 7) for r in trees(n)]
    a = T
    for j in range(1, 6):
        a = ((T, T), a)
        if j >= 3:
            cases.append(a)
    for r in cases:
        for w in range(weight(r)):
            h = symbolic(r, w)
            if h > 0:
                try:
                    recycle(r, w, h)
                except TimeoutError as e:
                    print(show(r), w, h, "UNKNOWN", e)
                break
    cross()
