"""Symbolic smoke tests for #59. A step limit is an error, never a negative answer."""
from functools import reduce

def app(f, *args):
    return reduce(lambda t, a: (t, a), args, f)

def power(f, n, x):
    for _ in range(n):
        x = (f, x)
    return x

def index(k, j):
    return power(k, j-1, k)

def choose(s, *xs):
    return app(s, *(power(app(s, *([s]*(j-1))), len(xs)-j, x)
                    for j, x in enumerate(xs, 1)), s)

def step(a, b, k):
    def left(t): return app(t, index(k, 2))
    def right(t): return app(t, index(k, 3))
    def state(r, j, data): return app(r, app(r, index(k, j), data))
    d = right(a)
    l, r = left(d), right(d)
    return choose(left(a),
        state(d, 2, b), d,
        state(d, 4, app(d, d, b)), state(l, 5, app(l, r, b)),
        app(l, b, k, app(r, b, k), k))

def body(a, b, h):
    return choose(h, step(a, b, h), a, b, a, b)

def head(t):
    stack = []
    for _ in range(250000):
        if isinstance(t, tuple):
            t, u = t
            stack.append(u)
        elif t == 'K' and len(stack) >= 2:
            t = stack.pop()
            stack.pop()
        elif t == 'R' and len(stack) >= 3:
            t = body(stack.pop(), stack.pop(), stack.pop())
        else:
            return t, stack
    raise RuntimeError('step limit')

def normal(t):
    t, stack = head(t)
    return app(t, *(normal(x) for x in reversed(stack)))

def star(t, *xs):
    return reduce(lambda a, b: app(a, b, 'K'), xs, t)

def state(j, d):
    return app('R', app('R', index('K', j), d))

z = 'z'
p = app(z,z)
assert len(head(app('R','u','v','h'))[1]) == 6
assert normal(app('R', p, p, power('K',6,z))) == z
assert normal(app('R', z, p, index('K',2))) == z
assert normal(app('R', p, z, index('K',3))) == z
K1, S1 = state(1,'R'), state(3,'R')
assert normal(star(K1,'x')) == state(2,'x')
assert normal(star(K1,'x','y')) == 'x'
assert normal(star(S1,'f')) == state(4,app('R','R','f'))
assert normal(star(S1,'f','g')) == state(5,app('R','f','g'))
assert normal(star(S1,'f','g','x')) == star(star('f','x'),star('g','x'))
c = app('R','R',app('R','f','g'))
l, r = index('K',2), index('K',3)
assert [normal(app(c,*path)) for path in [(l,), (r,l), (r,r)]] == ['R','f','g']
n0 = star(K1,star(S1,K1,K1))
n1 = star(S1,star(S1,star(K1,S1),K1),n0)
assert normal(star(n0,K1,z)) == z
assert normal(star(n1,K1,z,z)) == z
assert normal(star(z,z)) != z
print('All five state transitions, probe, readbacks, three fields and numeral controls passed.')
