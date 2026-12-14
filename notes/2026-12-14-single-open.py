"""Open activation for Q=z ((z z) (z z)). This test assumes a supplied t."""
if not __debug__:
    raise RuntimeError("enable assertions")

nodes, ids, memo = [], {}, {}


def intern(v):
    if v not in ids:
        if len(nodes) >= 500000:
            raise TimeoutError("nodes")
        ids[v] = len(nodes)
        nodes.append(v)
    return ids[v]


K, U, F = map(intern, "KUF")


def ap(t, *args):
    for x in args:
        t = intern((t, x))
    return t


def pad(n, t=K):
    for _ in range(n):
        t = ap(K, t)
    return t


def put(v):
    return ap(U, pad(2, v))


def W(a, b):
    return ap(U, ap(K, a), b)


def three(v):
    return W(put(v), put(K))


def seven(n):
    return W(W(three(pad(n+13)), put(K)), put(K))


def Q(x):
    y = ap(x, x)
    return ap(x, ap(y, y))


p = 230
slots = {0: seven(60), 1: seven(120), 2: seven(180)}
H, A = W(K, U), three(pad(9))
for j, n, v in [(54, 405, K), (159, 298, U), (42, 416, K), (61, 598, K),
                (201, 257, H), (200, 470, K), (211, 248, H),
                (121, 1020, K), (222, 236, K)]:
    assert j not in slots
    slots[j] = pad(n, v)

values = [put(slots.get(i, K)) for i in range(p)]
C = W(*values[-2:])
for f in reversed(values[:-2]):
    C = W(f, C)

names = [intern(f"X{i}") for i in range(5)]
tags = [intern(f"T{i}") for i in range(5)]
terms = [W(C, ap(U, pad(2, ap(U, pad(9, x))))) for x in names]
expand = dict(zip(tags, terms, strict=True))


def extend(event, arg):
    if event is None:
        return None
    tag, stack, cost = event
    return tag, stack + (arg,), cost


# An event records the last entry into a tagged copy and its operand stack.
# These entries carry no cost. Each tag denotes an actual K,U,X tree.
def head(source):
    todo = [source]
    while todo:
        if len(todo) > 12000:
            raise TimeoutError("depth")
        t = todo[-1]
        if t in memo:
            todo.pop()
            continue
        if t in expand:
            # A partial U with two arguments.
            memo[t] = expand[t], 0, (t, (), 0)
            continue
        v = nodes[t]
        if type(v) is str:
            memo[t] = t, 0, None
            continue
        op, z = v
        if op not in memo:
            todo.append(op)
            continue
        h, cost, last = memo[op]
        event = extend(last, z)
        pair = nodes[h]
        if type(pair) is tuple and pair[0] == K:
            nxt = pair[1]
        elif (type(pair) is tuple and type(nodes[pair[0]]) is tuple
              and nodes[pair[0]][0] == U):
            a, b = nodes[pair[0]][1], pair[1]
            nxt = ap(b, ap(a, Q(z), z), z)
        else:
            memo[t] = ap(h, z), cost, event
            continue
        if nxt not in memo:
            todo.append(nxt)
            continue
        end, tail, recent = memo[nxt]
        if recent:
            tag, args, before = recent
            event = tag, args, cost+1+before
        memo[t] = end, cost+1+tail, event
    return memo[source]


def direct(t, args):
    """Ungroup application nodes onto a literal stack. Never cache a reduction."""
    stack = list(reversed(args))
    count = 0
    last = None
    for _ in range(500000):
        if t in expand:
            last = (t, tuple(reversed(stack)), count)
            t = expand[t]
        elif isinstance(nodes[t], tuple):
            t, v = nodes[t]
            stack.append(v)
        elif t == K and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
            count += 1
        elif t == U and len(stack) >= 3:
            a, t, z = stack.pop(), stack.pop(), stack.pop()
            block = ap(z, ap(ap(z, z), ap(z, z)))
            stack.extend([z, ap(a, block, z)])
            count += 1
        else:
            return ap(t, *reversed(stack)), count, last
    raise TimeoutError("stack operations")


def check():
    # A partial primitive never needs to enter its own operands here.
    for t in terms:
        assert direct(t, []) == (t, 0, None)
    a, b, c, d, e = tags
    q = ap(a, ap(ap(b, c), ap(d, e)))
    g = ap(U, K, K, e)
    tests = [("distinct", q), ("one", g)]
    for mode, t in tests:
        for suffix in [(), (K, U)]:
            args = (F, F, U, A, F, F) + suffix
            result = direct(t, args)
            assert result == head(ap(t, *args))
            end, count, (tag, pending, cost) = result
            assert pending == (U, A, F, F) + suffix and tag == e
            assert end == ap(names[-1], *suffix)
            assert direct(expand[tag], pending) == (end, count-cost, None)
            print(mode, "surplus", len(suffix), "start", len(args),
                  "last", nodes[tag], "height", len(pending), "gain", len(args)-len(pending),
                  "calls", cost, count, "PASS")

    # Replacing tags by actual open trees must preserve the result and cost.
    y = terms[-1]
    assert direct(ap(U, K, K, y), (F, F, U, A, F, F)) == (names[-1], 30777, None)
    print("direct open run without tags PASS")
    print("rows", len(memo), "nodes", len(nodes))


if __name__ == "__main__":
    check()
