"""Direct stack checks for the open equations at even height."""
import sys
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")
core = run_path(str(Path(__file__).with_name("2026-12-14-single-open.py")))
K, U, F, ap, pad, W, H, put, J, seven, nodes = (
    core[key] for key in "K U F ap pad W H put three seven nodes".split())
X, T = core["names"][0], core["tags"][0]


def test(h, limit=1000000):
    n = h+60
    row = {0: seven(n), 1: seven(2*n), 2: seven(3*n),
           44: pad(10*n-46), n-6: pad(9*n+5), n+1: pad(13*n-2),
           2*n+1: pad(22*n+20), 2*n+41: pad(8*n-44, U),
           4*n: pad(10*n+10), 4*n+1: pad(6*n-3, H),
           4*n+11: pad(6*n-12, H), 4*n+22: pad(6*n-24)}
    assert len(row) == 12 and max(row) < 5*n
    v = [put(row.get(i, K)) for i in range(5*n)]
    c = W(*v[-2:])
    for f in reversed(v[:-2]):
        c = W(f, c)
    t = W(c, ap(U, pad(2, ap(U, pad(9, X)))))
    a = J(pad(h+7))
    op, stack, cost, last = ap(U, K, K), [F,F,a,U,F,F,T], 0, None
    for _ in range(limit):
        if isinstance(nodes[op], tuple):
            op, arg = nodes[op]
            stack.append(arg)
        elif op == T:
            last = cost, tuple(stack)
            op = t
        elif op == K:
            op = stack.pop()
            stack.pop()
            cost += 1
        elif op == U:
            f, op, z = stack.pop(), stack.pop(), stack.pop()
            square = z
            for _ in range(h):
                square = ap(square, square)
            stack.extend([z, ap(f, ap(z, square), z)])
            cost += 1
        else:
            assert op == X and not stack and last[1] == (F,F,a,U)
            print(h, 10*n+1, last[0], cost-last[0], cost, "PASS")
            return
    raise TimeoutError(h)


if __name__ == "__main__":
    if sys.argv[1:] == ["--retry"]:
        print("retry with five million stack operations")
        test(8, 5000000)
        sys.exit(0)
    assert not sys.argv[1:]
    print("height width last-entry continuation total")
    for height in (2, 4, 6, 8):
        try:
            test(height)
        except TimeoutError:
            print(height, "UNKNOWN at one million stack operations")
