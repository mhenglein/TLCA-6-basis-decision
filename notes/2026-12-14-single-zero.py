"""Cross-check SingleZeroDecision and independently read the gain table.

Run after building FrontierResearch.SingleZeroDecision.
Indices 0,1,5 in the Lean test mean physical r=2,3,7.
"""

from csv import DictReader
from itertools import product
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def accepts(w, r):
    assert r >= 2 and w.startswith("L")
    if w.endswith("DD") or w.rsplit("DD", 1)[-1].startswith("LD"):
        return False
    if r == 2 and "DD" not in w and w.startswith("LLD") and w.endswith("L"):
        return False
    return all(w[:i].count("D") * 2 <= i for i in range(1, len(w))) and 2*w.count("D") < len(w)


def syntax():
    source = """
import FrontierResearch.SingleZeroDecision
open FrontierResearch SingleWord
def words : Nat → List Word
  | 0 => [.start]
  | i+1 => (words i).flatMap fun w => [.L w,.D w]
#eval (List.range 15).forM fun i =>
  [0,1,5].forM fun r =>
    IO.println (String.ofList ((words i).map fun w =>
      if SingleZeroDecision.accepts r w then '1' else '0'))
"""
    lines = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
                capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(lines) == 45
    print("length words r=2 r=3 r=7")
    total = [0, 0, 0, 0]
    for i in range(15):
        counts = [2**i]
        for r, line in zip([2, 3, 7], lines[3*i:3*i+3]):
            assert len(line) == 2**i
            for letters, bit in zip(product("LD", repeat=i), line):
                w = "L" + "".join(letters)
                assert bit == str(int(accepts(w, r))), (w, r, bit)
            counts.append(line.count("1"))
        assert counts[1] <= counts[2] == counts[3]
        print(i + 1, *counts)
        total = [a + b for a, b in zip(total, counts)]
    print("total", *total, "comparisons", 3*total[0], "PASS")


def table():
    seen = set()
    with open("results/single-zero.tsv", newline="") as source:
        for row in DictReader(source, delimiter="\t"):
            w = row["word"]
            r, n, l, hg, a, e, N, H, raw, expanded = (
                int(row[k]) for k in "r n out hg a e N H actual expanded".split())
            assert (w, r) not in seen
            seen.add((w, r))
            J, D = w.count("L"), w.count("D")
            assert n == a*(J-D) + 1-r-e and l == J*hg+D
            assert H == (J+1)*N+D+r and 0 < raw <= expanded
            assert J*(n-l) > D+r
            assert accepts(w, r) == ((w, r) != ("LLDL", 2))
    assert len(seen) == 10
    print("gain arithmetic", len(seen), "including LLDL r=2 PASS")


if __name__ == "__main__":
    syntax()
    table()
