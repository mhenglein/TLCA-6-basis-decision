"""Construct the five closed SK programs of section 7 from the paper.

The reference digest is the output of the Lean probe in verification.md.

Each leaf is one variable or a compiled literal in prefix notation.
A fork is a tuple until all binders of the current definition are gone.
"""
from hashlib import sha256


def app(f, *args):
    for arg in args:
        f = f, arg
    return f


def flatten(tree):
    if isinstance(tree, str):
        if set(tree) - set('KS@'):
            raise ValueError(f"unbound name {tree}")
        return tree
    return '@' + flatten(tree[0]) + flatten(tree[1])


I = flatten(app('S', 'K', 'K'))
B = flatten(app('S', ('K', 'S'), 'K'))


def abstract(z, tree):
    if isinstance(tree, str):
        return I if tree == z else ('K', tree)
    return app('S', abstract(z, tree[0]), abstract(z, tree[1]))


def compile_sk(names, tree):
    for z in reversed(names):
        tree = abstract(z, tree)
    return flatten(tree)


def fix(f):
    a = compile_sk('x', (f, ('x', 'x')))
    return flatten((a, a))


def programs():
    a, b, c, e, o, r, x = 'abceorx'
    nu = compile_sk('pab', (b, 'p'))
    h2 = compile_sk('reox', app(r, x, app(B, e, nu), app(B, o, nu)))
    h1 = compile_sk('reox', app(x, (o, 'K'), app(h2, r, e, o)))
    half = fix(compile_sk('rxeo', app(x, (e, 'K'), app(h1, r, e, o))))
    g1 = compile_sk('cab', app(c, (nu, a), b))
    g2 = compile_sk('rcx', app(r, x, (g1, c)))
    g = fix(compile_sk('rxc', app(half, x, (c, 'K'), app(g2, r, c))))
    d3 = compile_sk('rab', app(r, a, (r, b)))
    d2 = compile_sk('rx', app(g, x, (d3, r)))
    d1 = compile_sk('rx', app(x, 'S', (d2, r)))
    d0 = fix(compile_sk('rx', app(x, 'K', (d1, r))))
    w0 = compile_sk('x', app(d0, x, x))
    return nu, half, g, d0, w0


def check():
    trees = programs()
    digest = sha256(''.join(t + '\n' for t in trees).encode('ascii')).hexdigest()
    if digest != "e837bc0baebc4aa67b638c15504a1001138e74bf2d36b646d49a84625ddc1d9b":
        raise ValueError("SK programs differ from the Lean prefix printout")
    for name, tree in zip(('nu', 'Half', 'G', 'D0', 'W0'), trees, strict=True):
        weight = tree.count('K') * 564 + tree.count('S') * 570
        print(name, 'SK leaves', tree.count('@') + 1, 'weight', weight)
    print('Five prefix trees SHA-256', digest)


if __name__ == "__main__":
    check()
