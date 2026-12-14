"""Seven commands for U a b z = b z R[z] (a z) z, t=3.

Run with python3.12 -B. The finite tag test is sufficient only. A second
calculation uses literal K,U head steps, charging cached subtraces in full.
Limits and failed assertions interrupt the check. Neither excludes a rule.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")

# Blocks use None for z and pairs for application. Commands use a natural
# padding count for give and None for use. True selects H and False selects K.
z = None
unknown = ("unknown",)


def give(m, up):
    assert type(m) is int and m >= 0
    return m, up


def use(up):
    return None, up


def weight(r):
    """Return e+1 on nonleaves, counting the left spine and its first operand."""
    if r is z:
        return 0
    depth = 1
    while r[0] is not z:
        r = r[0]
        depth += 1
    first = r[1]
    return depth if first is z else depth - 1 + 11 + weight(first)


def good(h):
    return h >= 2


def apply_op(up, j):
    return ("value", j + 1) if up else ("guard", j)


def combine(code, a, b):
    match a, b:
        case ("guard", i), _:
            return "value", i
        case ("padded", m, up), _ if m > 0:
            return "padded", m - 1, up
        case ("padded", 0, up), ("value", j):
            return apply_op(up, j)
        case ("padded", 0, False), ("padded", m, up):
            return "padded", m + 1, up
        case ("value", i), ("value", j) if j <= 6:
            m, up = code[j]
            if m is None:
                return apply_op(up, j) if i == 0 else unknown
            spare = m - 3*i
            if spare >= 0:
                return "padded", spare, up
            if spare == -1:
                return apply_op(up, j)
            if spare == -2 and not up:
                return "value", i - 1
    return unknown


def compute(r, code):
    if r is z:
        return "value", 0
    return combine(code, compute(r[0], code), compute(r[1], code))


def accepts(r, code):
    assert len(code) == 7
    return compute(r, code) == ("guard", 6)


def test(r, code):
    return good(weight(r)) and accepts(r, code)


def leaves(r):
    return 1 if r is z else leaves(r[0]) + leaves(r[1])


K, U, F, X, Y, Z = range(6)


class Machine:
    """Intern raw terms. Reduce heads with an explicit stack of unfinished calls."""
    limit = 250_000

    def __init__(self, tree):
        self.tree = tree
        self.index = {}
        self.nodes = [None]*6
        self.memo = {i: (i, (), 0) for i in range(6)}

    def app(self, f, *args):
        for arg in args:
            node = f, arg
            if node not in self.index:
                assert len(self.nodes) < self.limit, "node cap"
                self.index[node] = len(self.nodes)
                self.nodes.append(node)
            f = self.index[node]
        return f

    def block(self, x, r):
        if r is z:
            return x
        return self.app(self.block(x, r[0]), self.block(x, r[1]))

    def head(self, x):
        todo, active = [], set()
        while x not in self.memo or todo:
            if x not in self.memo:
                assert x not in active, "cyclic head evaluation"
                active.add(x)
                left, right = self.nodes[x]
                todo.append((x, right, 0))
                x = left
                continue
            head, stack, cost = self.memo[x]
            term, right, charge = todo.pop()
            if right is not None:
                stack += (right,)
                if head == K and len(stack) == 2:
                    todo.append((term, None, cost + 1))
                    x = stack[0]
                    continue
                if head == U and len(stack) == 3:
                    a, b, v = stack
                    todo.append((term, None, cost + 1))
                    x = self.app(b, v, self.block(v, self.tree), self.app(a, v), v)
                    continue
            self.memo[term] = head, stack, cost + charge
            active.remove(term)
            x = term
        return self.memo[x]

    def closed_size(self, t):
        count, todo = 0, [t]
        while todo:
            x = todo.pop()
            if x in (K, U):
                count += 1
            else:
                assert x >= 6, "free marker in probe"
                todo.extend(self.nodes[x])
        return count

    def match(self, a, b):
        # Intermediate table equalities may require reduction inside K or U.
        if a == b:
            return
        h, xs, _ = self.head(a)
        k, ys, _ = self.head(b)
        assert (h, len(xs)) == (k, len(ys)), (h, len(xs), k, len(ys))
        for x, y in zip(xs, ys):
            self.match(x, y)


def literal(r, code, expected):
    """Build a closed probe from the requests, independently of tag evaluation."""
    h = weight(r)
    assert good(h) and len(code) == 7
    m = Machine(r)
    app = m.app

    def pad(n, x=K):
        assert n >= 0
        for _ in range(n):
            x = app(K, x)
        return x

    def w(x, y):
        return app(U, x, pad(2, y))

    def arm(x, y):
        return w(x, app(U, y))

    def initial(v):
        return app(U, app(K, v), K)

    def extend(c, v, size):
        a = app(U, app(K, v))
        return app(a, c) if size == 3 else w(c, a)

    def eleven(first):
        c = initial(first)
        for _ in range(3):
            c = extend(c, K, 3)
        return c

    H = w(K, U)
    d, f, s = h + 53, h + 123, 2*h + 200
    J, B = eleven(pad(d + 21)), pad(f)
    m.match(m.block(J, r), pad(54))
    receiver = extend(extend(eleven(pad(s)), K, 4), K, 4)
    lr = w(app(U, app(K, K)), receiver)
    cargo = arm(lr, pad(5, F))
    m.match(app(cargo, pad(25)), pad(4, F))
    y = pad(3, cargo)
    controls = (29, f - 24, s - 33, 42, 53, f)
    requests = [(j, pad(s - j + 5 + 3*i - 2)) for i, j in enumerate(controls, 1)]
    requests.extend([(s - 36, pad(39)), (d + 1, pad(s - (d + 1) + 5 + s - 1))])
    for i, (n, up) in enumerate(code):
        j = s - 3*i
        count = s - j + (4 if n is None else 5 + n)
        requests.append((j, pad(count, H if up else K)))
    # Follow SingleBeaconSlot.place. Reuse v in intermediate slots,
    # except for the K filler on the first of two four-slot extensions.
    c, pos = initial(J), 3
    for target, v in sorted(requests):
        if h == 4 and target == 53:
            # Put v one slot early. W(c,A(v)) x gives (c x) v (c x) x.
            assert pos == 42
            for _ in range(3):
                c = extend(c, K, 3)
                pos += 3
            assert pos + 2 == target
            c = w(c, initial(v))
            pos += 3
            assert pos == 54 and d + 1 == pos + 4
            continue
        gap = target - pos
        fours = gap % 3
        threes = (gap - 4*fours) // 3
        assert gap >= 3 and threes >= 0
        for i, size in enumerate([4]*fours + [3]*threes):
            c = extend(c, K if i == 0 and fours == 2 else v, size)
            pos += size
        assert pos == target
    assert pos == s and len(requests) == 15
    sender = w(app(U, app(K, B)), c)
    q = arm(sender, y)
    states = [q]
    for _ in range(6):
        states.append(app(H, states[-1]))
    for v, (n, up) in zip(states, code):
        op = H if up else K
        m.match(app(q, v), app(op, v) if n is None else pad(n, op))
    args = [pad(i, cargo) for i in (1, 2, 3)] + [pad(i, app(U, y)) for i in (0, 1, 2)]
    for i, x in enumerate(args, 1):
        m.match(app(q, x), pad(3*i - 2))
    m.match(app(q, cargo), pad(2, cargo))
    result = m.block(q, r)
    if expected == ("value", 7):
        m.match(result, app(H, states[6]))
        assert m.head(result)[0] == U
        return "- - U_head"
    assert expected == ("guard", 6)
    m.match(result, app(K, states[6]))
    g = app(U, K, app(K, K))
    for a in reversed([K]*3 + [U, K, K, app(U, sender)]):
        g = w(a, g)
    m.match(app(g, cargo), pad(2, cargo))
    p = app(U, lr)
    for a in reversed([K]*5 + [U, K, K]):
        p = w(a, w(p, g))
    m.match(app(p, F), cargo)
    probe = w(p, initial(pad(25)))
    size = m.closed_size(probe)
    m.match(app(probe, F, X), pad(1, F))
    # Charge only the literal saturated probe. Distinct inert fillers
    # and a further sentinel must have the identical head-step count.
    head, stack, calls = m.head(app(probe, F, X, X))
    assert (head, stack) == (F, ())
    assert m.head(app(probe, F, X, Y)) == (F, (), calls)
    assert m.head(app(probe, F, X, Y, Z)) == (F, (Z,), calls)
    return f"{size} {calls} PASS"


def small_shapes():
    levels = [[], [z]]
    for n in range(2, 9):
        levels.append([(a, b) for i in range(1, n) for a in levels[i] for b in levels[n-i]])
    return [tree for level in levels for tree in level]


def check_four(trees):
    # The newly admitted weight cannot meet the required path score
    # on trees with at most eight leaves (SingleSignalPath.need).
    def delta(tree):
        if tree is z:
            return 0
        return max(delta(tree[0]) - 1, delta(tree[1]) + 1)

    changed = [tree for tree in trees if weight(tree) == 4]
    bound = max(map(delta, changed))
    assert bound < 7
    print(f"weight 4 among trees with 1-8 leaves: {len(changed)} trees, maximum delta {bound}")


def check_small(r, code):
    # All shapes with 1 to 8 leaves, for the restricted use-only alphabet.
    trees = small_shapes()
    choices = [tuple(map(use, bits)) for bits in product((False, True), repeat=7)]
    assert len(trees) == 626 and len(choices) == 128
    winners = [(x, f) for x in trees for f in choices if test(x, f)]
    assert winners == [(r, code)]
    print(f"{len(trees)} trees (1-8 leaves) x {len(choices)} use-only codes: only right7 with HHHHHHK")
    check_four(trees)


def check_zero(short, comb, last):
    # Bound zero still allows give(0, up). Count all four choices per slot.
    assert [weight(tree) for tree in (short, comb, last)] == [14, 67, 2]
    alphabet = (use(True), use(False), give(0, True), give(0, False))
    counts = [sum(test(tree, f) for f in product(alphabet, repeat=7))
              for tree in (short, comb, last)]
    assert counts == [1024, 1, 0]
    print("bound 0 (16384 codes per tree), accepted on short, right7, last:", *counts)


def report(name, tree, code, h, label):
    assert weight(tree) == h and compute(tree, code) == label, name
    assert test(tree, code) == (label == ("guard", 6) and good(h))
    result = "- - SKIPPED"
    if test(tree, code) or label == ("value", 7):
        result = literal(tree, code, label)
    print(name, leaves(tree), h, "".join(map(str, label)), good(h), test(tree, code), result, flush=True)


def main():
    # C_{i+1} = (z z) C_i and R_{i+1} = z R_i with C_0 = R_0 = z.
    c, right, perfect = [z], [z], z
    for _ in range(7):
        c.append(((z, z), c[-1]))
        right.append((z, right[-1]))
        perfect = perfect, perfect
    up = (use(True),)*6
    comb = up + (use(False),)
    short = (give(0, True),) + (give(0, False),)*6
    beacon = (use(True),) + tuple(give(3*i - 1, i < 6) for i in range(1, 7))
    x = right[6]
    zz = z, z
    erased = zz, zz
    assert compute(erased, comb) == unknown
    assert combine(comb, ("value", 0), ("value", 7)) == unknown
    assert combine(comb, ("guard", 6), unknown) == ("value", 6)
    assert combine(comb, ("padded", 0, False), ("padded", 2, True)) == ("padded", 3, True)
    assert combine(up + (give(1, True),), ("value", 1), ("value", 6)) == unknown
    check_small(right[7], comb)
    check_zero(((z, c[1]), c[6]), right[7], (zz, x))
    print("case leaves weight tag good test probe_leaves grouped_calls raw")
    for case in [
        ("short", ((z, c[1]), c[6]), short, 14, ("guard", 6)),
        ("right7", right[7], comb, 67, ("guard", 6)),
        ("perfect7", perfect, beacon, 7, ("guard", 6)),
        ("last", (zz, x), up + (give(2, False),), 2, ("guard", 6)),
        ("spend", ((zz, x), x), up + (give(3, False),), 3, ("guard", 6)),
        ("previous", ((((zz, x), x), z), x), up + (give(1, False),), 5, ("guard", 6)),
        ("erase", ((((zz, x), erased), erased), x), up + (give(5, False),), 5, ("guard", 6)),
        ("gap5", (((zz, x), z), x), up + (give(4, False),), 4, ("guard", 6)),
        ("gap5_give", ((c[1], c[1]), c[6]),
         (give(0, True), give(3, False)) + (give(0, False),)*5, 4, ("guard", 6)),
        ("right7_wrong", right[7], up + (use(True),), 67, ("value", 7)),
        ("short_wrong", ((z, c[1]), c[6]), comb, 14, unknown),
    ]:
        report(*case)


if __name__ == "__main__":
    main()
