"""Literal K,U controls for U a b z -> b z F_4[z] (a z) z, with stack replay."""
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")

NODE_LIMIT, FRAME_LIMIT, ROW_LIMIT = 220000, 8192, 128
nodes, ids = [], {}


def intern(t):
    if t not in ids:
        if len(nodes) >= NODE_LIMIT:
            raise TimeoutError("node limit")
        ids[t] = len(nodes)
        nodes.append(t)
    return ids[t]


K, U, F, X, Y, Z = map(intern, "KUFXYZ")


def ap(t, *args):
    for a in args:
        t = intern((t, a))
    return t


def pad(n, t=K):
    assert n >= 0
    for _ in range(n):
        t = ap(K, t)
    return t


def W(f, g):
    return ap(U, f, pad(2, g))


def A(v):
    return ap(U, pad(1, v), K)


def send(stages, receiver):
    for f in reversed(stages):
        receiver = W(f, receiver)
    return receiver


H, p = W(K, U), ap(U, K, ap(K, K))


def three(c, v):
    return ap(U, pad(1, v), c)


def four(c, v):
    return W(c, ap(U, pad(1, v)))


def eleven(v):
    c = A(v)
    for _ in range(3):
        c = three(c, K)
    return c


def literal_tree(root):
    """Prefix encoding of the unshared tree. Reject every leaf except K,U."""
    stack, code = [root], bytearray()
    while stack:
        t = stack.pop()
        if t in (K, U):
            code.extend(nodes[t].encode("ascii"))
        else:
            assert isinstance(nodes[t], tuple)
            l, r = nodes[t]
            code.extend(b"*")
            stack.extend([r, l])
    return code


# Each row maps a source to a partial primitive or neutral expression
# and the number of grouped head contractions, charging every use.
rows = {}


def head(root):
    todo = [root]
    while todo:
        if len(todo) > FRAME_LIMIT:
            raise TimeoutError("evaluation depth")
        t = todo[-1]
        if t in rows:
            todo.pop()
            continue
        if isinstance(nodes[t], str):
            rows[t] = t, 0
            continue
        op, z = nodes[t]
        if op not in rows:
            todo.append(op)
            continue
        h, count = rows[op]
        args = nodes[h]
        if isinstance(args, tuple) and args[0] == K:
            nxt = args[1]
        elif (isinstance(args, tuple) and isinstance(nodes[args[0]], tuple)
              and nodes[args[0]][0] == U):
            a, b = nodes[args[0]][1], args[1]
            square = z
            for _ in range(4):
                square = ap(square, square)
            nxt = ap(b, z, square, ap(a, z), z)
        else:
            rows[t] = ap(h, z), count
            continue
        if nxt not in rows:
            todo.append(nxt)
            continue
        end, tail = rows[nxt]
        rows[t] = end, count + 1 + tail
    return rows[root]


def replay():
    """Check every row by a head stack using only previously checked paths."""
    known = {}
    longest = 0
    for source, claim in rows.items():
        t, stack, steps = source, [], 0
        for i in range(1, ROW_LIMIT+1):
            if t in known:
                t, n = known[t]
                steps += n
            elif isinstance(nodes[t], tuple):
                t, y = nodes[t]
                stack.append(y)
            elif t == K and len(stack) >= 2:
                t = stack.pop()
                stack.pop()
                steps += 1
            elif t == U and len(stack) >= 3:
                a, b, z = stack.pop(), stack.pop(), stack.pop()
                # Construct the literal 16-leaf block bottom-up.
                level = [z]*16
                while len(level) > 1:
                    level = [ap(l, r) for l, r in zip(level[::2], level[1::2])]
                t = ap(b, z, level[0], ap(a, z), z)
                steps += 1
            else:
                assert (ap(t, *reversed(stack)), steps) == claim
                if steps:
                    known[source] = claim
                longest = max(longest, i)
                break
        else:
            raise TimeoutError("stack replay row")
    print("replay PASS, rows", len(rows), "positive", len(known),
          "max operations per row", longest, "nodes", len(nodes))


def compare(t, u):
    """Table controls alone may compare inside matching K arguments."""
    while True:
        t, u = head(t)[0], head(u)[0]
        if t == u:
            return
        assert isinstance(nodes[t], tuple) and isinstance(nodes[u], tuple)
        assert nodes[t][0] == nodes[u][0] == K
        t, u = nodes[t][1], nodes[u][1]


def probe(label, source, target):
    end, count = head(source)
    assert end == target, (label, end, target)
    print(label, "PASS, grouped steps", count)


def appender(j0, b, slots):
    """C starts as A(j0). A special pair of extensions handles 46 to 51."""
    c = A(j0)
    pos = 3
    print("slots", *sorted(slots))
    for j in sorted(slots):
        gap = j - pos
        if gap == 5:
            assert (pos, j) == (46, 51)
            c = W(three(c, K), A(slots[j]))
            pos = j + 1
        else:
            fours = gap % 3
            threes = (gap - 4*fours) // 3
            assert gap > 0 and threes >= 0
            moves = [three]*threes + [four]*fours
            for move in moves[:-1]:
                c = move(c, K)
            c = moves[-1](c, slots[j])
            pos = j
    return W(ap(U, pad(1, b)), c)


def main():
    print("checker SHA-256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("limits: nodes", NODE_LIMIT, "frames", FRAME_LIMIT, "row", ROW_LIMIT)
    decoder = W(ap(U, pad(71)), four(four(eleven(pad(132)), K), K))
    j0 = eleven(pad(71))
    c0 = A(eleven(pad(73)))
    for _ in range(9):
        c0 = three(c0, K)
    selector = W(ap(U, pad(1)), c0)
    # T has width 103 and returns [2]K on w1, K on r and on F2[r].
    t_slots = {16: pad(103-16), 78: pad(103-78-2), 96: pad(103-96-2)}
    t = W(appender(j0, K, t_slots), ap(U, K))
    # q has width 118. The slots below are prescribed outputs.
    answers = {
        10: pad(11), 13: pad(8, H), 16: pad(5, H), 19: pad(2, H),
        25: pad(7), 28: pad(7), 35: pad(1), 39: pad(4), 42: pad(3, t),
        46: pad(4), 51: pad(1), 59: pad(4), 66: pad(7), 78: pad(6),
        81: pad(3, t), 93: pad(109), 96: pad(6), 99: pad(7),
        102: pad(12), 105: pad(8), 108: pad(5, H), 111: pad(2, H)
    }
    slots = {j: pad(118-j-2, value) for j, value in answers.items()}
    slots.update({7: pad(47), 22: pad(118-22-4), 70: pad(118-70-3, H)})
    l = appender(j0, pad(66), slots)
    change = W(ap(U, selector), p)
    stages = [K]*8 + [U, K, K, ap(U, l)]
    chain = send(stages[9:], p)
    chain = send(stages[8:9] + [chain], change)
    for i in (6, 4, 2):
        chain = send(stages[i:i+2] + [chain], p)
    erase = send(stages[:2], chain)
    stages = [K]*5 + [U, K, K, ap(U, decoder)]
    build = send(stages[6:], erase)
    for i in (4, 2, 0):
        build = send(stages[i:i+2] + [build], erase)
    d = W(build, A(pad(25)))
    code = literal_tree(d)
    print("D leaves", code.count(b"K")+code.count(b"U"),
          "K", code.count(b"K"), "U", code.count(b"U"))
    print("D prefix SHA-256", sha256(code).hexdigest())

    # Only the checks have external names.
    r = W(decoder, ap(U, pad(5, F)))
    y = pad(8, r)
    q = W(l, ap(U, y))
    q2 = ap(U, selector, q)
    v, w = [q], [q2]
    for _ in range(3):
        v.append(ap(H, v[-1]))
        w.append(ap(H, w[-1]))
    cs = [pad(i, r) for i in range(9)] + [pad(i, ap(U, y)) for i in range(3)]
    outputs = [pad(6), pad(7, r), pad(3, t), pad(7), pad(3, t), pad(7),
               pad(4), pad(7), pad(4), pad(1), pad(4), pad(7)]
    compare(ap(selector, j0), pad(18))
    compare(ap(selector, cs[9]), pad(4))
    compare(ap(q, j0), pad(1))
    compare(ap(q, pad(47)), pad(109))
    compare(ap(q, q), v[1])
    for i in range(1, 4):
        compare(ap(q, v[i]), pad(3*i-1, H if i < 3 else K))
    compare(ap(q, pad(1, v[3])), pad(12))
    for i in range(4):
        compare(ap(q, w[i]), pad(3*i+2, H if i < 3 else K))
    compare(ap(t, w[1]), pad(2))
    compare(ap(t, r), K)
    compare(ap(t, pad(78)), K)
    for start, expected in zip(cs, outputs, strict=True):
        compare(ap(q, start), expected)
    print("table checks PASS, 28 comparisons")
    probe("three erasures and decoder", ap(erase, r, *([Y]*3), pad(25),
                                             *([X]*4), Z), ap(F, Z))
    probe("D F X X -> F", ap(d, F, X, X), F)
    probe("D F X Y Z -> F Z", ap(d, F, X, Y, Z), ap(F, Z))
    replay()


if __name__ == "__main__":
    main()
