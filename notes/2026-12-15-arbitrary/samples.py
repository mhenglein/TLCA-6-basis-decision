"""Compare the two implementations and run small SK programs without the interpreter."""
import controls as c

PROBE = """
open FrontierResearch FrontierResearch.SingleArbitrary1215
def textSK : Diagonal.CL → String
  | .k => "K"
  | .s => "S"
  | .ap a b => "@" ++ textSK a ++ textSK b
def rawBits (m : Diagonal.CL) : String :=
  String.ofList ((Binary.inputBits (input m)).map (fun b => if b then '1' else '0'))
#eval IO.println (rawBits (Diagonal.numeral 0))
#eval IO.println (rawBits (Diagonal.numeral 1))
#eval IO.println (textSK universal)
#eval IO.println (textSK Turing.next)
#eval IO.println (textSK decoder)
#eval IO.println (textSK halve)
#eval IO.println (textSK (series 0))
#eval IO.println (textSK (series 42))
"""


def require(test, detail):
    if not test:
        raise ValueError(detail)


def bits(term):
    if isinstance(term, str):
        return {"a": "0110", "t": "010", "x": "00"}[term]
    return "1" + bits(term[0]) + bits(term[1])


def unpack(stream):
    stack = []
    for token in reversed(stream):
        if token == "@":
            stack.append((stack.pop(), stack.pop()))
        else:
            require(token in "SK", "not SK")
            stack.append(token)
    require(len(stack) == 1, "invalid tree")
    return stack.pop()


def head(tree):
    """Ordinary SK, with shared subtrees and no reduction cache."""
    pending = []
    for _ in range(500_000):
        while isinstance(tree, tuple):
            pending.append(tree[1])
            tree = tree[0]
        if tree == "K" and len(pending) >= 2:
            tree = pending.pop()
            pending.pop()
        elif tree == "S" and len(pending) >= 3:
            f, g, x = pending.pop(), pending.pop(), pending.pop()
            tree = ((f, x), (g, x))
        else:
            return tree, pending[::-1]
    raise RuntimeError("UNKNOWN: SK head budget reached")


def value(t):
    for i in range(128):
        h, args = head(c.ap(t, "z", "u"))
        if h == "z" and not args:
            return i
        require(h == "u" and len(args) == 1, "malformed numeral")
        t = args[0]
    raise RuntimeError("UNKNOWN: Scott readback budget reached")


def leaves(tree):
    pending = [tree]
    totals = {"a": 0, "t": 0, "x": 0}
    while pending:
        t = pending.pop()
        if isinstance(t, tuple):
            pending.extend(t)
        else:
            totals[t] += 1
    return totals


def check(report):
    small0, small1, *sk = report.splitlines()
    for n, (source, actual) in enumerate(((c.zero, small0), (c.one, small1))):
        # cons, arity 3, payload, cons, arity 2, outer leaf, nil
        expected = "11110" + bits(c.construct(source)) + "11100100"
        require(expected == actual, f"literal prefix bits for {n}")
        print(f"numeral {n}: all {len(actual)} input bits match")
    w, succ, decoder, divide, first, last = map(unpack, sk)

    def tally(i):
        return c.power(succ, i, "K")

    for i in range(44):
        h, args = head(c.ap(divide, tally(i), "even", "odd"))
        require(h == ("odd" if i % 2 else "even") and len(args) == 1, f"parity {i}")
        require(value(args[0]) == i // 2, f"half {i}")
    print("parity and Scott half match on 0 through 43")
    for i, expected in [(0, ("f", [])), (1, ("f", ["x", ("g", "x")]))]:
        t = c.ap(decoder, tally(i), "f", "g")
        if i:
            t = (t, "x")
        require(head(t) == expected, f"decoder tag {i}")
    for i, term in [(0, first), (42, last)]:
        require(term == (w, tally(i)), f"literal series {i}")
        a = leaves(c.construct(term))
        size = 8491657 + 19836 * i
        require(a == {"a": 1, "t": size, "x": 1}, f"leaf counts {i}")
        print(f"index {i}: exact source and leaf counts (1,{size},1)")
    require(head(c.ap(first, "f", "x", "y")) == ("x", []), "K K behavior")
    require(head(c.ap(last, "f", "x")) == ("x", []), "zero behavior")
    print("indices 0 and 42 pass the SK observations")
    outside = c.ap("a", "x", ("t", "t"))
    require(leaves(outside) == {"a": 1, "t": 2, "x": 1}, "outside shape")
    c.Evaluator(outside).check(c.ap("U", "K", "K", "X"), "X", "outside identity")
    print("outside pair passes the identity observation")
