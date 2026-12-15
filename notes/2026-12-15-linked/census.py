"""Independent syntax census for K with one a, one b and four z leaves.

Run directly to emit results/linked-census.tsv. The proof does not depend
on this program. verify.py also compares the executable Lean verdicts.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def shapes():
    # A full tree has 11 preorder symbols, five of them internal.
    # There must be a free child position until the final symbol.
    for nodes in combinations(range(11), 5):
        free = 1
        for i in range(11):
            if free == 0:
                break
            free += 1 if i in nodes else -1
        else:
            assert free == 0
            yield nodes


def labelled(nodes, a, b):
    def read():
        if next(positions) in nodes:
            return read(), read()
        leaf = next(leaves)
        return "a" if leaf == a else "b" if leaf == b else "z"

    positions, leaves = iter(range(11)), iter(range(6))
    body = read()
    assert list(positions) == list(leaves) == []
    return body


def show(t):
    if isinstance(t, str):
        return t
    return f"({show(t[0])} {show(t[1])})"


def feed(t, args):
    for arg in args:
        t = t, arg
    return t


def bases():
    z, sq = "z", ("z", "z")
    a, b = "a", "b"
    trees = [z, sq, (z, sq), (sq, z)]
    for outer, inner in [(a, b), (b, a)]:
        for length in (1, 2, 3):
            for blocks in product(trees, repeat=length):
                if sum(show(u).count("z") for u in blocks) != 3:
                    continue
                for cut in range(1, length + 1):
                    yield feed(outer, blocks[:cut]), (feed(inner, blocks[cut:]), z)
    yield ((b, z), (a, z)), sq
    yield ((a, z), (b, z)), sq
    yield (b, ((a, z), z)), sq
    yield (b, (a, z)), (sq, z)


def rows():
    prior = Path(__file__).resolve().parents[1] / "2026-12-14-single-fourth.py"
    classify = run_path(str(prior))["classify"]
    layouts, yes = list(shapes()), list(bases())
    assert len(layouts) == 42
    assert len(yes) == len(set(yes)) == 22
    changed = (("b", ("a", "z")), ("z", ("z", "z")))
    data = {}
    for layout in layouts:
        for a, b in permutations(range(6), 2):
            body = labelled(layout, a, b)
            old = classify(body)
            name = show(body)
            assert name not in data
            assert old.split()[0] in {"positive", "negative", "open"}
            assert (old == "open right") == (body == changed)
            assert old.startswith("positive ") == (body in yes)
            data[name] = ("yes" if body in yes else "no", old)
    assert len(data) == 1260
    assert Counter(q for q, _ in data.values()) == {"yes": 22, "no": 1238}
    assert Counter(p.split()[0] for _, p in data.values()) == {
        "positive": 22, "negative": 1237, "open": 1}
    assert data[show(changed)] == ("no", "open right")
    return data


def table(data):
    return "body\tcomplete\tC080\n" + "".join(
        f"{t}\t{q}\t{old}\n" for t, (q, old) in sorted(data.items()))


# An independent execution check only. Theorems do not import this file.
LEAN_CHECK = r"""
open FrontierResearch SingleLinked1215 SingleRightForm
def notationOf : TriadRows.Row → String
  | .leaf none => "z"
  | .leaf (some none) => "b"
  | .leaf (some (some none)) => "a"
  | .fork p q => "(" ++ notationOf p ++ " " ++ notationOf q ++ ")"

#eval show IO Unit from do
  for row in allFour do
    unless fourInput row do throw (IO.userError "bad input in allFour")
    let verdict := if acceptsFour row then "yes" else "no"
    IO.println (notationOf row ++ "\t" ++ verdict)
  let aa := Body.fork TriadRows.kr TriadRows.kr
  let zz := Body.fork TriadRows.hole TriadRows.hole
  let wrongBinder := Body.fork (Body.fork aa aa) (Body.fork TriadRows.gr TriadRows.hole)
  let missingB := Body.fork aa (Body.fork zz zz)
  for row in [TriadRows.hole, wrongBinder, missingB,
              Body.fork rule TriadRows.hole, Body.fork rule TriadRows.kr] do
    if fourInput row || acceptsFour row then throw (IO.userError "bad domain guard")
"""


def cross_check(actual, saved):
    data = rows()
    if table(data) != saved:
        raise RuntimeError("census file differs")
    expected = sorted(f"{t}\t{q}" for t, (q, _) in data.items())
    if sorted(actual.splitlines()) != expected:
        raise RuntimeError("Lean and preorder census differ")


if __name__ == "__main__":
    print(table(rows()), end="")
