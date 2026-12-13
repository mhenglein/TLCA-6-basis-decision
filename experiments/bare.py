"""E006. Execute the projections of the bare-value construction by beta steps."""
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class Lam:
    names: tuple
    body: object


def ap(f, *args):
    return (f, *args) if args else f


def bind(xs, body):
    return Lam(tuple(xs), body) if xs else body


def skip(count, body):
    if count < 0:
        raise ValueError(count)
    return bind(("_",) * count, body)


def projection(n, j):
    if not 1 <= j <= n:
        raise ValueError((n, j))
    return bind(["_"] * (j - 1) + ["picked"] + ["_"] * (n - j), "picked")


def observe(t):
    # Weak head reduction with closures. Arguments are never pre-evaluated.
    env, stack = {}, []
    for _ in range(10000):
        if isinstance(t, tuple):
            stack.extend((a, env) for a in reversed(t[1:]))
            t = t[0]
        elif isinstance(t, Lam):
            if len(stack) < len(t.names):
                return False
            env = env.copy()
            for x in t.names:
                arg = stack.pop()
                if x != "_":
                    env[x] = arg
            t = t.body
        elif t in env:
            t, env = env[t]
        elif t == "z":
            return not stack
        else:
            raise ValueError(("unexpected variable", t))
    raise TimeoutError("UNKNOWN after 10000 machine steps")


Z = "z"
P = ap(Z, Z)
I, K = projection(1, 1), projection(2, 1)
T = bind(["u", "v"], ap("v", "u"))


def check(term, expected):
    if observe(term) != expected:
        raise ValueError("unexpected head result")


def marked(f, *args):
    for arg in args:
        f = ap(f, arg, I)
    return f


def options(f, limit):
    # Unary case. The first observation is raw. The other two use markers.
    outcomes = [observe(ap(f, Z, P))]
    for length in range(1, limit + 1):
        eraser = skip(2 * length, Z)
        outcomes.extend([observe(marked(f, eraser)), observe(marked(f, P, eraser))])
    return sum(outcomes)


def raw_controls(limit):
    c = ap(K, ap(K, I))
    u = bind(["b", "_", "v", "_", "w", "_"], ap("b", K, c, "v", "w"))
    for t in [marked(K, Z), marked(T, Z), marked(u, K, Z, P), marked(u, T, P, Z)]:
        check(t, True)
    check(marked(u, K, P, Z), False)
    # The extra alternatives force the common value K in this example.
    if options(K, limit) != 1 or options(T, limit) != 0:
        raise ValueError("incorrect alias decision")
    for n in range(1, limit + 1):
        tail = [I, I] * n
        call = bind(["x", "_"], ap("x", *tail))
        receive = bind(["x", "_", "h", "_"], ap("h", "x", *tail[1:]))
        if options(call, limit) != 1 or options(receive, limit) != 1:
            raise ValueError("missed length or wrong surplus")


def protocol():
    # Explicit histories: the outer caller F has one slot per branch plus y.
    # The unary caller U also encounters itself as a bare receiver.
    m = 12
    lengths = {g: i * (m + 1) for i, g in enumerate("FGUN", 1)}
    classes = {
        "identity": (1, 1, 0),
        "first": (2, 1, 0),
        "second": (2, 2, 0),
        "bare-G": (3, 3, lengths["G"]),
        "full-G": (1, 1, lengths["G"]),
        "full-N": (1, 1, lengths["N"]),
        "bare-U": (1, 1, lengths["U"]),
        "bare-F": (9, 2, lengths["F"]),
    }
    count = len(classes)
    delta = max(lengths.values()) + m + 1
    d = m * delta
    probes = [projection(i * delta, i * delta) for i in range(1, m + 1)]
    slots = [I] * d
    seen = set()
    for pos, (r, j, length) in enumerate(classes.values(), 1):
        s = j * delta - (length + m - r)
        if not 1 <= s <= d or s in seen:
            raise ValueError("probe collision")
        seen.add(s)
        slots[s - 1] = skip(d - s, projection(count, pos))

    def caller(name, params, others):
        branches = []
        for pos, (kind, (r, _, length)) in enumerate(classes.items(), 1):
            e = length + lengths[name] - r
            if name == "U":
                # U(U) contracts to the nullary receiver N.
                result = nullary if kind == "bare-U" else I
                branches.append(skip(e, result))
            elif kind == "full-G":
                # Keep G's second child, after all other children of F.
                result = ap(projection(count + 2, count + 2), *others, "a", "b")
                branches.append(bind(["a", "b"], skip(e - 2, result)))
            else:
                branches.append(skip(e, ap(projection(count, pos), *others)))
        msg = ap("y", *probes, *slots, *branches)
        return bind(params, ap("y", *([msg] * lengths[name])))

    nullary = bind(["h"], ap("h", *([I] * lengths["N"])))
    g = bind(["a", "b", "h"], ap("h", "a", "b", *([I] * (lengths["G"] - 2))))
    u = caller("U", ["y"], [])
    xs = [f"x{i}" for i in range(count)]
    f = caller("F", [xs[0], "y", *xs[1:]], xs)
    check(ap(u, u, skip(lengths["N"], Z)), True)
    check(ap(u, u, skip(lengths["N"] - 1, Z)), False)

    values = [I, K, projection(2, 2), g, ap(g, P, Z), nullary, u, f]
    for i, term in enumerate(values):
        for positive in [False, True]:
            args = [P] * count
            if i == 4:
                term = ap(g, P if positive else Z, Z if positive else P)
            elif positive:
                args[i] = Z
            check(ap(f, args[0], term, *args[1:]), positive)
    # The same first projection, written with different parameter names.
    check(ap(f, P, bind(["left", "right"], "left"), Z, *([P] * 6)), True)
    return count


if __name__ == "__main__":
    try:
        classes = protocol()
        raw_controls(12)
        print(json.dumps(dict(status="PASS", summary="literal lambda head reduction",
                              classes=classes, self_application=True,
                              marked_length_sweep=12, old_false_positive_excluded=True)))
    except TimeoutError as error:
        print(json.dumps(dict(status="UNKNOWN", summary=str(error))))
