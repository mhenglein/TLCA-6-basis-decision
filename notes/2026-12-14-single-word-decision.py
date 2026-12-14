"""Read the Lean Boolean test and independently reduce literal K,U terms.

Run in the checkout after building FrontierResearch.SingleWordDecision.
Each program takes three extra distinct inputs. Composed counts add the
separately tested returns to the cost of the chain and exit. Full counts
also run the entire chain directly. A fuel exception is inconclusive.
"""
from itertools import product
from subprocess import run


def syntax():
    source = """
import FrontierResearch.SingleWordDecision
open FrontierResearch SingleWord
def words : Nat → List Word
  | 0 => [.start]
  | i+1 => (words i).flatMap fun w => [.L w,.D w]
#eval (List.range 15).forM fun i =>
  IO.println (String.ofList ((words i).map fun w => if SingleWordDecision.accepts w then '1' else '0'))
"""
    rows = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
               capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(rows) == 15
    print("length total accepted")
    for n, row in enumerate(rows):
        assert len(row) == 2**n
        for letters, bit in zip(product("LD", repeat=n), row):
            word = "L"+"".join(letters)
            ok = all(word[:i].count("L")*2 >= i for i in range(1, n+2))
            ok = ok and word.count("L")*2 > len(word)
            ok = ok and word.endswith("L") and ("D" not in word or word.rstrip("L").endswith("DD"))
            assert bit == str(int(ok)), word
        print(n+1, len(row), row.count("1"))


K, U, X, Z = 'KUXZ'

def nest(op, n, x):
    assert n >= 0
    for _ in range(n):
        x = (op, x)
    return x

def pad(n, x):
    return nest(K, n, x)

def ap(x, *args):
    for y in args:
        x = (x, y)
    return x

def case(m, w, r, full=False, cap=250000, full_cap=2500000):
    assert set(w) == set('LD') and m >= 2 and (r >= 1)
    k = len(w) - len(w.rstrip('L'))
    assert k >= 1 and w[:-k].endswith('DD')
    J = w.count('L')
    D = w.count('D')
    d = J - D
    M = m + r
    B = M + r
    j = k - 1
    assert d > 0 and all((w[:i].count('D') <= w[:i].count('L') for i in range(len(w))))
    C = J * M + D + 1
    h0 = J * M + D + B
    t = 2 * (J - k) * (M - 1) + D - w.count('LD')
    Delta = J * M + 2 * J * (M - 1) + 2 * D - w.count('LD')
    T0 = Delta + 2 * r

    def W(a, b):
        return ap(U, a, pad(m, b))

    def H(a, b):
        return W((U, a), (U, b))

    def rho(a, z):
        for c in w:
            z = (a, z) if c == 'L' else (z, a)
        return z


    # Literal primitives on a left spine, with no appender shortcuts.
    def head(label, p, stack=(), fuel=cap):
        stack = list(reversed(stack))
        calls = 0
        for n in range(fuel + 1):
            while type(p) == tuple:
                p, y = p
                stack.append(y)
            if p == K and len(stack) >= 2:
                p = stack.pop()
                stack.pop()
            elif p == U and len(stack) >= 3:
                a, p, v = (stack.pop(), stack.pop(), stack.pop())
                stack.extend([a] * r)
                stack.append(rho(a, v))
                stack.extend([a] * m)
                calls += 1
            else:
                return (p, stack[::-1], n, calls)
        raise RuntimeError((label, 'fuel', fuel, m, w, r))

    def checkhead(label, p, stack, last, size):
        term, args, cnt, us = head(label, p, stack)
        assert term == last and len(args) == size, (label, term, len(args), size, cnt, us)
        return args
    R = nest(U, j, U)

    def boost(A, count, kind1):
        assert 0 <= kind1 <= count
        for n in range(count):
            q = U if n < kind1 else nest(U, k, U)
            A = W(U, W((U, q), A))
        return A

    def cut_data(n):
        kind1 = (n + (d - 1) * Delta) % d
        erasures = (n + (d - 1) * Delta - kind1) // d
        assert d * erasures == n + (d - 1) * Delta - kind1
        return (kind1, erasures)

    def cut(A, n):
        kind1, erasures = cut_data(n)
        A = boost(A, d - 1, kind1)
        for _ in range(erasures):
            A = W(K, A)
        return A

    def cut_tail(n):
        return 2 * r * (d - 1) + r * cut_data(n)[1]
    n0 = J * M + D - r
    base = J * h0 + D + h0 + (2 * d - 1) * T0 + r
    kind1 = (n0 + base + t + j * 2 * (M - 1) + C - 3 - d) % (2 * d)
    E = boost(H(K, K), 2 * d - 1, kind1)
    s = base - kind1
    b = (n0 + s + t + j * 2 * (M - 1) + C - 3) // d
    assert b > 0 and b % 2 and (b * d == n0 + s + t + j * 2 * (M - 1) + C - 3)
    As = W(H(R, K), E)
    P = pad(M, As)
    Aargs = checkhead('phase appender', As, [X], X, s)
    assert Aargs[0] is R and Aargs[1] is R
    sigma = X
    for c in w[:-k]:
        sigma = (U, sigma) if c == 'L' else (sigma, U)
    checkhead('sigma', sigma, [], X, t)
    phase = rho((U, P), rho(U, X))
    checkhead('one trigger', phase, [Z], X, s + t + j * 2 * (M - 1) + C - 2)
    corr = (U, Z)
    for _ in range(b):
        corr = rho(K, corr)
    corr = rho((U, P), rho(U, corr))
    assert checkhead('exact correction', corr, [Z] * n0, U, 1) == [Z]
    h = h0 + (M + B + 3) * (1 + r + cut_tail(C - 2)) - 1 + cut_tail(1)
    N = J * h + D + B
    u = M + 2
    i = N + u - 1
    z0 = J * N + D + r + (N if m == 2 else h0)
    c = (U, pad(i + 2 * M - 3, K))
    v = pad(h + N + 2 * M - 2 - i - 2, U)
    if m == 2:
        p = pad(N - u + 2 * M - 4, U)
    else:
        A = H(pad(N + h0 + B - 2, U), K)
        p = pad(N - u + m - 4, A)
    e = pad(z0 + M - 4, U)
    y = pad(N + M - 3 + s, U)
    prefix = [c, c, e] + [K] * (M - 3) + [y, p] + [K] * (B - 1) + [v, K]
    assert len(prefix) == M + B + 3
    L = H(K, K)
    for coef in reversed(prefix):
        L = cut(W((U, coef), L), C - 2)
    L = cut(L, 1)
    ls = checkhead('fixed appender L', L, [X], X, h)
    assert all((x is y0 for x, y0 in zip(ls, prefix)))
    assert ls[M] is y and ls[u - 1] is p and (ls[u + B - 1] is v)
    exit_cost = B + 3 * M - 2 + j * 2 * (M - 1)
    a = 1
    while True:
        n = a * d - t + 3 - exit_cost - r
        if a * d >= t and n >= 1 and (J * (n - C) > D + r):
            break
        a += 2
    # Two more K stages give another valid tower with larger gain.
    a += 2
    n += 2 * d
    g = (U, pad(N - B, (U, R)))
    V = (U, L)
    phasecoef = (U, P)
    operators = [g] + [K] * a + [U] + [K] * b + [U, phasecoef, V]
    T = X
    for f in operators:
        T = rho(f, T)
    F = (U, T)
    ss = checkhead('intermediate T', T, [Z], Z, N)
    assert all((x is y0 for x, y0 in zip(ss, prefix)))
    assert all((ss[offset] is ls[offset] for offset in (0, 1, 2, M, u - 1, u + B - 1)))
    stack = [f for f in reversed(operators[1:]) for _ in range(r)]
    assert len(stack) % 2 == 0
    labels = []
    resets = {}
    for mode, f, second in [('V', V, Z), ('UP', phasecoef, Z), ('U', U, Z), ('KK', K, K)]:
        o, st, count, us = head(mode, F, [f, second])
        assert o == U and len(st) == 1 and (st[0] is T), (mode, o, len(st), count)
        resets[id(f)] = (count, us)
        labels.append((mode, count))
    # Each stage costs one U and m K steps. No reset used its dummy input.
    moves = len(operators) * (m + 1)
    u_calls = len(operators)
    for left, right in zip(stack[::2], stack[1::2]):
        assert left != K or right == K
        cost, us = resets[id(left)]
        moves += cost
        u_calls += us
    fillers = [f'v{i}' for i in range(n)]
    surplus = ['tail-a', 'tail-b', 'tail-c']
    o, st, count, us = head('exit', F, [g] * r + fillers + surplus)
    assert o == X and len(st) == C + 3 and (st[-3:] == surplus), (o, len(st), count)
    moves += count
    u_calls += us
    if full:
        closed = U
        for f in reversed(operators):
            closed = W(f, closed)
        o, st, actual, ua = head('uninterrupted', closed, [X] + fillers + surplus, full_cap)
        assert o == X and len(st) == C + 3 and (st[-3:] == surplus)
        assert (actual, ua) == (moves, u_calls), ((actual, ua), (moves, u_calls))
    mode = "full" if full else "composed"
    print(m, r, w, a, b, h, N, n, C, mode, moves, u_calls, flush=True)


if __name__ == "__main__":
    syntax()
    print("m r word a b h N inputs residual mode steps U-steps (three further inputs retained)")
    case(2, "LLDDL", 1, True)
    case(3, "LLDDL", 1, True, full_cap=4_000_000)
    for sample in [(4, "LDLLDDL", 2), (2, "LLLDDL", 2), (2, "LLDDLL", 2),
                   (2, "LLLDDDL", 1), (2, "LLDDLLL", 1),
                   (3, "LDLLDDLL", 3), (4, "LLDDLLL", 3)]:
        case(*sample, cap=900_000)
