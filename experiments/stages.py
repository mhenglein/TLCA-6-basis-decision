"""E007. Reduce request terms on several shorter uses of the same function."""
import json

from bare import I, K, P, Z, ap, bind, check, projection, skip


def build(n, j, chosen):
    # A single G, a unary caller U and a unary receiver V. The caller
    # and G can both invoke any of G's partial applications before j.
    m = n + 1
    lg, lu, lv, request = (a * (m + 1) for a in range(1, 5))
    triples = {k: (n - k, j - k, lg) for k in range(j)}
    triples.update(V=(1, 1, lv), read=(1, 1, request))
    delta = request + m + 1
    d = m * delta
    probes = [projection(t * delta, t * delta) for t in range(1, m + 1)]
    slots = [I] * d
    for pos, (r, head, count) in enumerate(triples.values(), 1):
        s = head * delta - (count + m - r)
        if not 1 <= s <= d or slots[s - 1] != I:
            raise ValueError("invalid slot")
        slots[s - 1] = skip(d - s, projection(len(triples), pos))

    def read(y, k, i):
        q = bind(["u"], ap("u", projection(j - 1, i), *([I] * (request - 1))))
        return ap(y, *([q] * (n - k)))

    def call(names, head, length):
        y = names[head - 1]
        rest = names[:head - 1] + names[head:]
        branches = []
        for key, (r, _, count) in triples.items():
            e = length + count - r
            if key == "read":
                body = ap("a", *names[:head - 1])
                branches.append(bind(["a"], skip(request + length - 2, body)))
            elif key == "V":
                h = projection(len(rest) + 1, len(rest) + 1)
                branches.append(bind(["data"], skip(e - 1, ap(h, *rest, "data"))))
            elif key == 0:
                branches.append(I)  # unused
            else:
                values = [read(y, key, i) for i in range(1, key + 1)]
                h = projection(len(rest) + key, len(rest) + chosen[key])
                branches.append(skip(e, ap(h, *rest, *values)))
        msg = ap(y, *probes, *slots, *branches)
        return bind(names, ap(y, *([msg] * length)))

    g = call([f"x{i}" for i in range(n)], j, lg)
    u = call(["t"], 1, lu)
    v = bind(["b", "h"], ap("h", "b", *([I] * (lv - 1))))
    return g, u, v


def main():
    cases = reads = nested = 0
    for n in range(2, 7):
        for j in range(2, n + 1):
            for offset in range(j - 1):
                positions = {k: 1 + offset % k for k in range(1, j)}
                g, u, v = build(n, j, positions)
                cases += 1

                def full(child):
                    return ap(g, *([P] * (j - 1)), child, *([P] * (n - j)))

                for positive in [True, False]:
                    value = Z if positive else P
                    other = P if positive else Z
                    check(full(ap(v, value)), positive)
                    for k, i in positions.items():
                        data = [other] * k
                        data[i - 1] = value
                        partial = ap(g, *data)
                        check(ap(u, partial), positive)
                        check(full(partial), positive)
                        reads += 2
                        # First read a suspended call. Then read its lone child.
                        data[i - 1] = ap(g, value)
                        check(ap(u, ap(u, ap(g, *data))), positive)
                        nested += 1

    for count in range(4):
        check(ap(K, Z, *([I] * count)), count == 1)
        check(ap(K, ap(K, Z), *([I] * count)), count == 2)

    print(json.dumps(dict(status="PASS", summary="short calls with retained arguments",
                          constructions=cases, reads=reads, nested=nested,
                          direct_receivers=2 * cases, eraser_checks=8)))


if __name__ == "__main__":
    try:
        main()
    except TimeoutError as error:
        print(json.dumps(dict(status="UNKNOWN", summary=str(error))))
