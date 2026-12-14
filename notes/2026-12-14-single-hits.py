"""Direct controls for the LLD exclusion. Run after building SingleHitDecision.
The check uses the expanded rule at every grouped head step. A cap is UNKNOWN.
"""
from collections import Counter
from itertools import product
from runpy import run_path
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")

lib = run_path("notes/2026-12-14-single-ending.py")
put, subst, expose, word, rule = (lib[k] for k in ("put", "subst", "expose", "word", "rule"))
K, U, X, F, Y = "KUXFY"


def rejects(w):
    return w.startswith("LLD") and w.endswith("L") and "DD" not in w


def grammar():
    source = """
import FrontierResearch.SingleHitDecision
open FrontierResearch SingleWord
def words : Nat → List Word
  | 0 => [.start]
  | i+1 => (words i).flatMap fun w => [.L w,.D w]
#eval (List.range 15).forM fun i =>
  IO.println (String.ofList ((words i).map fun w =>
    if SingleHitGrammar.test w then '1' else '0'))
"""
    lines = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
                capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(lines) == 15
    for i, bits in enumerate(lines):
        assert len(bits) == 2**i
        for letters, bit in zip(product("LD", repeat=i), bits):
            w = "L" + "".join(letters)
            assert bit == str(int(rejects(w))), (w, bit)
    print("grammar words", sum(map(len, lines)), "rejected", sum(s.count("1") for s in lines))


def pad(n, a):
    for _ in range(n):
        a = (K, a)
    return a


def check(w):
    row = rule(0, 2, w)
    n = 2*w.count("L")+w.count("D")+1
    a, v = put(K, U, X), put(K, F, X)
    b = (a, v)
    q = word(b, w, Y)
    calls = []

    def get(p, args, who, count=None):
        res = expose(row, p, args, limit=512)
        if res is None:
            raise RuntimeError((w, "UNKNOWN"))
        tag, rest, cost = res
        assert tag == who and (count is None or len(rest) == count), (w, tag, len(rest))
        calls.append(cost)
        return rest

    get(q, [], U, 2)
    for z in (K, U, X, F, q):
        for x in get(q, [z], Y, n):
            get(x, [], F)
    prefix = put(U, b, a)
    full = get(prefix, [Y], Y, n+4)
    assert full[-1] == q
    for x in full[:-1]:
        get(x, [], F)
    p = (prefix, pad(n+2, U))
    args = get(p, [], U, 2)
    assert args[0] == v
    for z in (K, U, X, F, q):
        get(p, [z], U, 0)
    get(prefix, [pad(n+2, X)], X, 2)
    return len(calls), max(calls)


def boundary():
    for w in ("LLD", "LLDDL"):
        row = rule(0, 2, w)
        q = word((U, F), w, Y)
        plain = expose(row, q, [])
        triggered = expose(row, q, [K])
        assert plain is not None and triggered is not None
        slots = [expose(row, x, []) for x in triggered[1]]
        assert all(x is not None for x in slots)
        missed = sum(x[0] != F for x in slots)
        assert (plain[0], missed) == ((Y, 1) if w == "LLD" else (U, 1))
        print(w, "head before trigger", plain[0], "non-hit slots after trigger", missed)


def survey():
    trees = [subst(t, {K: K, U: U, "f": X}) for n in range(1, 5)
             for t in lib["lib"]["lib"]["programs"](n)]
    pure = [t for t in trees if X not in repr(t)]
    counts = Counter()
    for w in ("LLDL", "LLDLL", "LLDLDL", "LLDLLDL", "LLDLDLDLL"):
        assert rejects(w)
        row = rule(0, 2, w)
        for name, candidates, args, depth in (("turn", pure, [F, X], 1),
                                              ("composition", trees, [F], 2)):
            for tree in candidates:
                t, xs = tree, args
                for i in range(depth+1):
                    res = expose(row, t, xs, limit=96)
                    if res is None:
                        counts[name + " UNKNOWN"] += 1
                        break
                    y, ys, _ = res
                    if i == depth:
                        assert (y, ys) != (F, []), (w, tree)
                        counts[name + " missed bare F"] += 1
                        break
                    if y != X or len(ys) != 1:
                        counts[name + " missed unary X " + str(i)] += 1
                        break
                    t, xs = ys[0], []
    print("closed", len(pure), "one name", len(trees), "words", 5, "cap", 96)
    for key, count in sorted(counts.items()):
        print(key, count)


if __name__ == "__main__":
    grammar()
    tests = [check(w) for i in range(8) for letters in product("LD", repeat=i)
             if rejects(w := "LLD" + "".join(letters) + "L")]
    print("word cases", len(tests), "direct paths", sum(t[0] for t in tests),
          "max steps", max(t[1] for t in tests), "cap", 512)
    boundary()
    survey()
