"""Symbolic smoke tests for #62. A step limit is an error, never a negative answer."""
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

def macro(g, k, a):
    return app(g, app(g, k, a))

def stage(g, k, j, d):
    return macro(g, k, app(macro(g, k, index(k,j)), d))

def step(a,b,k):
    l, r = index(k,2), index(k,3)
    m = index(k,5)
    d = app(a,r)
    f, g = app(d,l), app(d,r)
    return choose(app(a,l),stage(d,k,2,b),d,
        stage(d,k,4,app(macro(d,k,d),b)),stage(f,k,5,app(macro(f,k,g),b)),
        app(f,b,m,app(g,b,m),m))

def arm(a,b,h):
    w = app(h,h)
    v = app(w,h)
    u = app(v,h)
    return app(h,power(app(a,a,a),12,a),power(w,3,a),power(v,2,b),
               app(u,b),step(a,b,app(u,h)),h)

def switch(t):
    w = app(t,t)
    e = app(w,w)
    return app(e,e,w)

def body(t,b,h):
    s = switch(t)
    p = arm(app(t,app(t,t)),b,h)
    def sel(q): return app(s,app(s,p),q,s)
    d = h
    for _ in range(7):
        d = sel(d)
    return sel(app('J',app(t,t),b,d))

# J is an uninterpreted symbol. All left-branch tests must run without it.
# Share already computed heads of identical subtrees. Key by object
# identity so large repeated subtrees never need recursive hashing.
memo = {}
def head(t):
    if not isinstance(t,tuple):
        return t, []
    if id(t) in memo:
        return memo[id(t)][1]
    if len(memo) > 150000:
        raise RuntimeError('node limit')
    a, b = t
    h, old = head(a)
    stack = [b, *old]
    if h == 'K' and len(stack)==2:
        result = head(stack[1])
    elif h == 'U' and len(stack)==3:
        result = head(body(*reversed(stack)))
    else:
        result = (h,stack)
    memo[id(t)] = (t,result)
    return result

def normal(t):
    t,stack = head(t)
    return app(t,*(normal(x) for x in reversed(stack)))

def pair(f,g): return app(macro('U','K',f),g)

def star(t,*xs):
    return reduce(lambda a,b: app(a,b,index('K',5)),xs,t)

def state(j,d): return stage('U','K',j,d)

B = app('U','K','f')
assert normal(app(B,B)) == index('K',4)
assert normal(switch(B)) == 'K'
assert normal(app(B,app(B,B))) == 'f'
assert normal(app('U',app('K','K'),'b','x')) == app('J','K','b','x')
z = 'z'
p = app(z,z)
assert len(head(app(pair('a','b'),'h'))[1]) == 6
assert normal(app(pair(p,p), power('K',6,z))) == z
assert normal(app(pair(z,p),index('K',2))) == z
assert normal(app(pair(p,z),index('K',3))) == z
K1,S1 = state(1,'U'),state(3,'U')
assert normal(star(K1,'x')) == state(2,'x')
assert normal(star(K1,'x','y')) == 'x'
assert normal(star(S1,'f')) == state(4,pair('U','f'))
assert normal(star(S1,'f','g')) == state(5,pair('f','g'))
assert normal(star(S1,'f','g','x')) == star(star('f','x'),star('g','x'))
c = pair('U',pair('f','g'))
l,r = index('K',2),index('K',3)
assert [normal(app(c,*path)) for path in [(l,),(r,l),(r,r)]] == ['U','f','g']
n0 = star(K1,star(S1,K1,K1))
n1 = star(S1,star(S1,star(K1,S1),K1),n0)
assert normal(star(n0,K1,z)) == z
assert normal(star(n1,K1,z,z)) == z
assert normal(star(z,z)) != z
print('Self-application, switch, decoder, checker, five state transitions, probe, readbacks, three fields and numeral controls passed.')
