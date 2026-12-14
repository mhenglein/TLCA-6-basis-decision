"""Compare the Lean rejection grammar with the last long D-run.
Exercise two-inert-name consequences by substituting the whole rule.
Build FrontierResearch.SingleShortBlock first. Caps give UNKNOWN.
"""
from collections import Counter
from itertools import product
from re import finditer
from runpy import run_path
from subprocess import run

lib = run_path("notes/2026-12-14-single-ending.py")
K, U, X, F = "KUXF"
rule, expose, word, subst = (lib[k] for k in ("rule", "expose", "word", "subst"))


def rejected(m, r, w):
    runs = list(finditer("DD+", w))
    if not runs:
        return w.startswith("LD")
    last = runs[-1]
    return (m == 0 and r == 1 and len(last.group()) == 2) or w[last.end():].startswith("LD")


def grammar():
    source = """
import FrontierResearch.SingleShortBlock
open FrontierResearch SingleWord
def words : Nat → List Word
  | 0 => [.start]
  | i+1 => (words i).flatMap fun w => [.L w,.D w]
#eval [0,1].forM fun m => [0,1,3].forM fun r =>
  (List.range 14).forM fun i =>
    IO.println (String.ofList ((words i).map fun w =>
      if SingleShortBlock.test m r w then '1' else '0'))
"""
    lines = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
                capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(lines) == 6*14
    print("m r words rejected by this grammar alone")
    for m, r in product((0, 1), (1, 2, 4)):
        good = total = 0
        for i in range(14):
            bits = lines.pop(0)
            assert len(bits) == 2**i
            for letters, bit in zip(product("LD", repeat=i), bits):
                w = "L" + "".join(letters)
                assert bit == str(int(rejected(m, r, w))), (m, r, w)
            good += bits.count("1")
            total += len(bits)
        print(m, r, total, good)


def survey():
    trees = [subst(t, {K: K, U: U, "f": X}) for n in range(1, 5)
             for t in lib["lib"]["lib"]["programs"](n)]
    pure = [t for t in trees if X not in repr(t)]
    counts = Counter()
    words = ("LD", "LDLL", "LDLLD", "LLDDL", "LLDDLD", "LLDDLDDLL",
             "LLLDDDLDL", "LLLDDLLD", "LLLDDLLDLDL", "LLDDLDLLD")
    for m, r, w in product((0, 1), (1, 2, 4), words):
        if not rejected(m, r, w):
            continue
        row = rule(m, r, w)
        counts["rules"] += 1
        for name, candidates, args, depth in (("turn", pure, [F, X], 1),
                                                ("composition", trees, [F], 2)):
            for tree in candidates:
                t, xs = tree, args
                for i in range(depth+1):
                    res = expose(row, t, xs, limit=96)
                    if res is None:
                        counts[name + " unknown"] += 1
                        break
                    y, ys, _ = res
                    if i == depth:
                        assert (y, ys) != (F, []), (m, r, w, tree)
                        counts[name + " payload"] += 1
                        break
                    if y != X or len(ys) != 1:
                        counts[name + " miss" + str(i)] += 1
                        break
                    t, xs = ys[0], []
    print("closed trees", len(pure), "one-name trees", len(trees), "cap", 96)
    for key, count in sorted(counts.items()):
        print(key, count)


def partial():
    print("m r prefix through DD on F, rule LLDDL, head and residual count")
    for m, r in product((0, 1), (1, 2)):
        y, l, _ = expose(rule(m, r, "LLDDL"), word(U, "LLDD", F), [], limit=512)
        assert (y == U and len(l) == 2) if (m, r) == (0, 1) else y == F
        print(m, r, y, len(l))


if __name__ == "__main__":
    grammar()
    survey()
    partial()
