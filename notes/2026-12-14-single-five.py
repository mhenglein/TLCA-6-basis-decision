"""Literal K,U controls for U a b z -> b z F_5[z] (a z) z, with stack replay."""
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


def appender(d, f, s, answers, special):
    """Answers are values after selection and erasure. Special slots are literal."""
    width = s + 7
    slots = dict(special)
    for j, t in answers + [(d+1, pad(s-1))]:
        assert j not in slots
        slots[j] = pad(width-j-2, t)
    for i in range(5):
        j = s - 3*i
        assert j not in slots
        slots[j] = pad(width-j-2+3*i-1, K if i == 4 else H)
    print("width", width, "programmed positions", *sorted(slots))
    c = A(eleven(pad(d+21)))
    current = 3
    for j in sorted(slots):
        gap = j - current
        fours = gap % 3
        threes = (gap - 4*fours) // 3
        assert threes >= 0 and gap > 0
        extensions = [three]*threes + [four]*fours
        for extend in extensions[:-1]:
            c = extend(c, K)
        c = extensions[-1](c, slots[j])
        current = j
    assert current == s
    return W(ap(U, pad(f+1)), c)


def witness():
    decoder = W(ap(U, pad(135)), four(four(eleven(pad(212)), K), K))
    inner = appender(58, 129, 212, [
        (105, pad(1)), (179, pad(4)), (160, pad(7)), (89, pad(1)),
        (42, pad(4)), (53, pad(7)), (129, pad(10)), (176, pad(6))],
        {7: K, 29: pad(219-29-4)})
    outer = appender(269, 339, 638, [
        (123, pad(1, p)), (55, pad(1)), (253, pad(4)),
        (264, pad(7)), (339, pad(10))], {})
    g = send([K]*3 + [U, K, K, ap(U, outer)], p)
    stages = [K]*5 + [U, K, K, ap(U, inner)]
    first = send(stages[5:], g)
    second = send(stages[2:5] + [first], g)
    erase = send(stages[:2], second)
    stages = [K]*5 + [U, K, K, ap(U, decoder)]
    build = send(stages[6:], erase)
    for i in (4, 2, 0):
        build = send(stages[i:i+2] + [build], erase)
    d = W(build, A(pad(25)))
    # Free names enter only the tests.
    r = W(decoder, ap(U, pad(5, F)))
    q = W(inner, ap(U, pad(5, r)))
    big = W(outer, ap(U, pad(3, q)))
    return d, erase, r, q, big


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
            for _ in range(5):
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
                # Construct the literal 32-leaf block bottom-up.
                level = [z]*32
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


def table(q, arg, n, outputs):
    v = q
    for i in range(5):
        target = ap(H, q) if i == 0 else pad(3*i-1, H if i < 4 else K)
        compare(ap(q, v), target)
        v = ap(H, v)
    controls = [pad(i, arg) for i in range(1, n+1)]
    controls += [pad(i, ap(U, pad(n, arg))) for i in range(3)]
    for c, target in zip(controls, outputs, strict=True):
        if target is not None:
            compare(ap(q, c), target)


def probe(label, source, target):
    end, count = head(source)
    assert end == target, (label, end, target)
    print(label, "PASS, grouped steps", count)


def main():
    print("checker SHA-256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("limits: nodes", NODE_LIMIT, "frames", FRAME_LIMIT, "row", ROW_LIMIT)
    d, erase, r, q, big = witness()
    code = literal_tree(d)
    print("D leaves", code.count(b"K")+code.count(b"U"),
          "K", code.count(b"K"), "U", code.count(b"U"))
    print("D prefix SHA-256", sha256(code).hexdigest())
    probe("D F X X -> F", ap(d, F, X, X), F)
    probe("D F X Y Z -> F Z", ap(d, F, X, Y, Z), ap(F, Z))
    probe("three erasures and decoder", ap(erase, r, *([Y]*3), pad(25),
                                             *([X]*4), Z), ap(F, Z))
    compare(ap(q, r), pad(6))
    table(q, r, 5, [pad(4, r)] + [pad(j) for j in (1, 4, 7, 1, 4, 7, 10)])
    table(big, q, 3, [None, pad(1, p)] + [pad(j) for j in (1, 4, 7, 10)])
    print("table checks PASS, 14 inner and 10 outer")
    replay()


if __name__ == "__main__":
    main()
