"""Compare SingleUnitDecision.literal against a direct test on strings.

Run after building FrontierResearch.SingleUnitDecision. Each pair below
uses physical counts. Lean takes the predecessor of the trailing count.
"""

from itertools import product
from re import findall
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def accepts(w, m, r):
    assert w.startswith("L") and m >= 0 and r >= 1
    balance = 0
    for c in w:
        balance += 1 if c == 'L' else -1
        if balance < 0:
            return False
    if not balance:
        return False
    if m >= 2:
        return "D" not in w or (w.endswith("L") and w.rstrip("L").endswith("DD"))
    if w.endswith("DD") or w.rsplit("DD", 1)[-1].startswith("LD"):
        return False
    if m == 0 and r == 1:
        return w != "L" and findall("DD+", w)[-1:] != ["DD"]
    if m == 0 and r == 2:
        return "DD" in w or not (w.startswith("LLD") and w.endswith("L"))
    return True


def syntax():
    source = """
import FrontierResearch.SingleUnitDecision
open FrontierResearch SingleWord
def words : Nat → List Word
  | 0 => [.start]
  | i+1 => (words i).flatMap fun w => [.L w,.D w]
#eval (List.range 15).forM fun i => do
  let all := words i
  [0,1,2,5].forM fun m =>
    [1,2,3,7].forM fun r =>
      IO.println (String.ofList (all.map fun w =>
        if SingleUnitDecision.literal m (r-1) w then '1' else '0'))
"""
    lines = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
                capture_output=True, text=True, check=True).stdout.splitlines()
    pairs = list(product([0, 1, 2, 5], [1, 2, 3, 7]))
    assert len(lines) == 15 * len(pairs)
    print("length words", *(f"m{m}r{r}" for m, r in pairs))
    total = [0] * (1 + len(pairs))
    for i in range(15):
        ws = ["L" + "".join(t) for t in product("LD", repeat=i)]
        counts = [len(ws)]
        for k, (m, r) in enumerate(pairs):
            line = lines[i * len(pairs) + k]
            assert len(line) == len(ws)
            for w, bit in zip(ws, line):
                assert bit == str(int(accepts(w, m, r))), (w, m, r, bit)
            counts.append(line.count("1"))
        print(i + 1, *counts)
        total = [a + b for a, b in zip(total, counts)]
    print("total", *total)
    print("comparisons", len(pairs) * total[0], "PASS")


if __name__ == "__main__":
    syntax()
