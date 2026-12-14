"""Finite returns for b (a Q1 ... Qn z) z. Literal K,U controls at the end."""
import sys
from collections import Counter
from hashlib import sha256
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")

shadow = run_path(str(Path(__file__).with_name("2026-12-14-single-shadow.py")))
body, lists, check_list = [shadow[k] for k in ("body", "lists", "check_list")]
inner = shadow["inner"]
ap, pad, leaves = [inner[k] for k in ("ap", "pad", "leaves")]
K, U, Z = "KUz"


def mixed(t, odd=False):
    if isinstance(t, str):
        return (t != "b") != odd
    return any(mixed(a, not odd) for a in t)


# Nonnegative integers are marker depths. Negative numbers are fresh names.
def outcomes(t, table, latest):
    if t == Z:
        yield 0, table, latest
        return
    for a, ta, la in outcomes(t[0], table, latest):
        if a > 0:
            yield a - 1, ta, la
            continue
        for b, tb, lb in outcomes(t[1], ta, la):
            key = (a, b)
            if key in tb:
                yield tb[key], tb, lb
                continue
            if b >= 0:
                yield b + 1, {**tb, key: b+1}, lb
            yield lb - 1, {**tb, key: lb-1}, lb - 1


@cache
def best(t):
    return max(outcomes(t, {}, 0), key=lambda out: out[0])


def show(t):
    return "*" + show(t[0]) + show(t[1]) if type(t) is tuple else t


def compare():
    total = Counter()
    print("leaves Y N unknown new tables old-only")
    pending = []
    for n in range(10):
        cnt = Counter()
        for qs in lists(n):
            old = check_list(qs)[0]
            high = any(best(t)[0] >= i+2 for i, t in enumerate(reversed(qs)))
            parity = mixed(body(qs))
            yes = high and parity
            assert old != "N" or not yes, qs
            assert old != "Y" or parity
            cnt["Y" if yes else old] += 1
            if yes and old == "?":
                pending.append(qs)
                cnt["new"] += 1
            cnt["pure"] += int(yes)
            cnt["old"] += int(old == "Y" and not yes)
        print(n, *(cnt[c] for c in ("Y", "N", "?", "new", "pure", "old")))
        total.update(cnt)
    print("totals", sorted(total.items()))
    return pending

def program(qs, pos, plan):
    height, table, last = plan
    n, s = len(qs), -last
    m = max([0] + [j for a, j in table])
    base = m + 4*s + 4
    p = base + m + 2
    L = 2*p - 1 + 4*s + 4

    def w(a):
        return U, pad(n, a)

    def W(a, b):
        return w(a), b

    def put(v):
        return w((K, v))

    def prefix(row):
        vals = [put(row.pop(i, K)) for i in range(p)]
        term = W(*vals[-2:])
        for f in reversed(vals[:-2]):
            term = W(f, term)
        return term

    labels = {}
    for a in range(-s, 1):
        width = L if a == 0 else L + 2 - 4*a
        row = {}

        def store(i, v):
            assert i not in row and i >= 0
            row[i] = v

        def constant(e, c):
            assert c < a and c in labels
            store(e, pad(width-e-2, labels[c]))

        for j in range(m+1):
            c = table.get((a, j))
            if c is not None and c >= 0:
                assert c == j+1
                e = width - 1
            else:
                e = base + j
                if c is not None:
                    constant(e, c)
            store(j, pad(L+e-j-1, K))
            if j == 0:
                for i in range(1, s+1):
                    if (a, -i) in table:
                        constant(e-4*i-2, table[a, -i])

        c = prefix(row)
        cursor = 2*p-1
        if a:
            c = W(c, put(K))
            cursor += 2
        for _ in range(s if not a else s-a+1):
            c = W(c, W(put(K), put(row.pop(cursor+1, K))))
            cursor += 4
        if not a:
            c = W(c, put(K))
            cursor += 4   # includes the two final operands of the marker
        assert cursor == width and not row
        labels[a] = c

    def send(j, g):
        for _ in range(j):
            g = W(K, g)
        return g

    d = height - (n - pos - 1)
    assert d >= 2
    g = ap(U, pad(pos, K), K)
    j = d - 2
    prog = send(j, W(U, W(w(labels[0]), g)))
    while j < n + 4:
        prog = send(d-1, W(prog, g))
        j += d-1
    return W(prog, w(pad(L-1, K))), j-n-2, L


def square(i):
    f = Z
    for _ in range(i):
        f = (f, f)
    return f


def line(ds):
    q = Z
    for d in reversed(ds):
        q = square(d), q
    return q

def contract(qs, prog, d):
    nodes, ids, memo = [], {}, {}
    rule = body(qs)

    def intern(v):
        if v not in ids:
            if len(nodes) >= 350000:
                raise TimeoutError("node limit")
            ids[v] = len(nodes)
            nodes.append(v)
        return ids[v]

    def tree(v, env):
        if isinstance(v, tuple):
            return intern((tree(v[0], env), tree(v[1], env)))
        return env[v]

    def apply(t, *args):
        for arg in args:
            t = intern((t, arg))
        return t

    k, u, f, x, sentinel = map(intern, "KUFX!")
    root = tree(prog, {K: k, U: u})

    def evaluate(source):
        if source in memo:
            return memo[source]
        v = nodes[source]
        if type(v) is str:
            result = (source, 0)
        else:
            h, n = evaluate(v[0])
            z = v[1]
            pair = nodes[h]
            if type(pair) is tuple and pair[0] == k:
                dest = pair[1]
            elif (type(pair) is tuple and type(nodes[pair[0]]) is tuple
                  and nodes[pair[0]][0] == u):
                dest = tree(rule, {"a": nodes[pair[0]][1], "b": pair[1], Z: z})
            else:
                memo[source] = (apply(h, z), n)
                return memo[source]
            end, m = evaluate(dest)
            result = (end, n + 1 + m)
        memo[source] = result
        return result

    end, count = evaluate(apply(root, f, *([x]*d)))
    assert end == f
    args = [intern(str(j)) for j in range(d)]
    assert evaluate(apply(root, f, *args, sentinel)) == (apply(f, sentinel), count)

    # Explicit stack proof with direct inner list construction.
    def block(q, z):
        return z if q == Z else apply(block(q[0], z), block(q[1], z))

    certified = {}
    for source, claim in memo.items():
        t, stack, cost = source, [], 0
        for _ in range(128):
            if t in certified:
                t, n = certified[t]
                cost += n
            elif type(nodes[t]) is tuple:
                t, operand = nodes[t]
                stack.append(operand)
            elif t == k and len(stack) >= 2:
                t = stack.pop()
                stack.pop()
                cost += 1
            elif t == u and len(stack) >= 3:
                a, b, z = stack.pop(), stack.pop(), stack.pop()
                for q in qs:
                    a = apply(a, block(q, z))
                t = apply(b, apply(a, z), z)
                cost += 1
            else:
                assert (apply(t, *reversed(stack)), cost) == claim
                if cost:
                    certified[source] = claim
                break
        else:
            raise TimeoutError("stack limit")
    result = count, len(memo), len(nodes)
    # Release the largest containers between lists, including closures.
    nodes.clear()
    ids.clear()
    memo.clear()
    return result


def verify(qs):
    pos = next(i for i, t in enumerate(qs) if best(t)[0] >= len(qs)-i+1)
    plan = best(qs[pos])
    prog, d, width = program(qs, pos, plan)
    assert d >= 2
    return d, width, leaves(prog), *contract(qs, prog, d)


def run():
    pending = compare()
    print("additional returns, lengths 1..4, factor heights 0..2")
    cases = 0
    for h in range(1, 5):
        for ds in product(range(3), repeat=h):
            if not ds[-1] and any(ds):
                continue
            q = line(ds)
            assert best(q)[0] == h
            cases += 1
    print("chain tests PASS", cases)
    assert best(square(2))[0] < 2
    assert best(line([2, 1, 2]))[0] == 3
    print("control depth width leaves calls rows nodes")
    for ds in ([0, 1], [3, 1], [2, 3], [0, 2, 0, 1]):
        print(ds, *verify((line(ds),)))
    for extra in [(), (Z,)]:
        qs = extra + (line([2, 1, 2]),)
        assert mixed(body(qs)) == (not extra)
        print("parity", mixed(body(qs)), *verify(qs))
    print("new programs, depth distribution, maxima (leaves steps rows nodes), total rows, digest")
    digest, counts = sha256(), Counter()
    maxima = [0]*4
    rows = 0
    for qs in pending:
        try:
            data = verify(qs)
        except (TimeoutError, RecursionError) as error:
            print("UNKNOWN", show(body(qs)), str(error))
            continue
        counts[data[0]] += 1
        rows += data[-2]
        maxima = list(map(max, maxima, data[2:]))
        digest.update((show(body(qs)) + " " + str(data) + "\n").encode())
    print(sum(counts.values()), sorted(counts.items()), maxima, rows, digest.hexdigest())


def retry():
    # Two CPython 3.12.4 recursion overflows in the original run.
    keys = {"**b**a*z**z**zz*z*z*zzzzz", "**b**a**zz**z*z*z*z*zzzzz"}
    sys.setrecursionlimit(5000)
    for qs in lists(9):
        name = show(body(qs))
        if name in keys:
            keys.remove(name)
            print("retry 5000", name, *verify(qs))
    assert not keys


def aligned():
    # Independently compute the alignment condition directly on the list.
    def matches(t, d):
        if t == Z:
            return d % 2 == 1
        return all(matches(q, d+1) for q in t)

    print("parity exclusions: leaves aligned outside-old-N high-and-aligned")
    total = Counter()
    for size in range(10):
        counts = Counter()
        for qs in lists(size):
            ok = len(qs) % 2 == 0 and all(
                matches(t, 4+i) for i, t in enumerate(reversed(qs)))
            assert ok != mixed(body(qs))
            if ok:
                counts["aligned"] += 1
                old = check_list(qs)[0]
                assert old != "Y"
                counts["additional"] += int(old == "?")
                high = any(best(t)[0] >= i+2 for i, t in enumerate(reversed(qs)))
                assert not high or old == "?"
                counts["deep"] += int(high)
        print(size, *(counts[k] for k in ("aligned", "additional", "deep")))
        total.update(counts)
    print("total", sorted(total.items()))


if __name__ == "__main__":
    if sys.argv[1:] == ["--parity"]:
        aligned()
    elif sys.argv[1:] == ["--retry"]:
        retry()
    else:
        assert not sys.argv[1:]
        run()
