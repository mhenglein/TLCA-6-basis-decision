"""Bottom-up budget sets, direct leaf paths and independent grouped head runs.

Use Python 3.12 from the repository root after building SingleShadowDecision.
"""
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
from subprocess import run

if not __debug__:
    raise RuntimeError("run with assertions enabled")

inner = run_path(str(Path(__file__).with_name("2026-12-14-single-inner.py")))
ap, cas, trees, lists, bounds, build, observe, leaves = (
    inner[k] for k in "ap cas trees lists bounds build observe leaves".split()
)
Z = "z"


def body(qs):
    return ap("b", ap("a", *qs, Z), Z)


def depth(t):
    return 0 if isinstance(t, str) else 1 + max(map(depth, t))


def accepted(t, slot, d, want_tower):
    # Compute full sets of budgets bottom up. Along a path
    # each descent changes a proposed budget by at most two units.
    cap = abs(d) + 2 * depth(t) + 2
    ints = set(range(-cap, cap + 1))
    pos = set(range(1, cap + 1))

    def move(s, n):
        return {b + n for b in s}

    def budgets(p, marked):
        if isinstance(p, str):
            return (pos | {0}, pos, pos) if p == slot else (ints, ints, pos)
        a, b = p
        A, B, C = budgets(a, marked)
        X, Y, H = budgets(b, marked | {a})
        seen = slot in marked or slot == a
        cost = int(p not in marked)
        lo, hi = move(A, -1), move(B, -1)
        if not cost:
            lo |= move(C, -2) & (pos | {0})
            if 1 in C:
                hi.add(0)
        ordinary = lo & move(X, cost)
        strict = hi & move(X if seen else Y, cost)
        right = move(H if cost else X, 1)
        if cost and (b == slot or 0 in (X if seen else Y)):
            right.add(1)
        return ordinary, strict, pos & move(C, -1) & right

    return d in budgets(t, set())[2 if want_tower else 0]


def blocked(t):
    return all(accepted(t, slot, d, slot == Z) for slot, d in zip("abz", (-2, -1, 1)))


def spans(t):
    if t == Z:
        return {0}
    return {n + 1 for a in t for n in spans(a)}


def paths(t, k=0):
    if t == Z:
        yield k
    elif len(spans(t)) == 1:
        yield k + 1
    else:
        yield from paths(t[0], k - 1)
        yield from paths(t[1], k + 1)


def check_list(qs):
    old = bounds(qs)
    excluded = blocked(body(qs))
    compressed = all(max(paths(t)) <= i+1 for i, t in enumerate(reversed(qs)))
    assert old != "N" or compressed
    assert excluded or not compressed or not qs
    assert old != "Y" or not (excluded or compressed)
    verdict = "N" if excluded or compressed else old
    return verdict, int(excluded), int(compressed), int(old == "N")


def label(t, it):
    return next(it) if t == Z else tuple(label(a, it) for a in t)


def lean(t):
    if isinstance(t, str):
        return {"a": "kr", "b": "gr", "z": "hole"}[t]
    return "(.fork " + lean(t[0]) + " " + lean(t[1]) + ")"


def compare():
    sixty = [label(t, iter(w)) for t in trees(4) for w in sorted(set(permutations("abzz")))]
    assert len(sixty) == len(set(sixty)) == 60
    rows = ",".join(map(lean, sixty))
    source = """
import FrontierResearch.SingleShadowDecision
open FrontierResearch SingleShape SingleShadowDecision SingleShadowTest TriadRows
def groups : Nat → List (List Block × List (List Block))
  | 0 => [([], [[]])]
  | n+1 =>
    let t := groups n
    let earlier := t.drop 1
    let a : List Block := if n=0 then [dot] else (earlier.zip earlier.reverse).flatMap fun p =>
      p.1.1.flatMap fun x => p.2.1.map fun y => Body.fork x y
    let newer : List (List Block × List (List Block)) := earlier ++ [(a, [])]
    let ls : List (List Block) := (newer.zip t.reverse).flatMap fun p =>
      p.1.1.flatMap fun x => p.2.2.map fun ys => x :: ys
    t ++ [(a, ls)]
def code : Option Bool → Char
  | none => '?'
  | some true => 'Y'
  | some false => 'N'
def samples : List Row := [ROWS]
#eval show IO Unit from do
  IO.println (String.ofList (samples.map fun t => code (some (test t))))
  for (_,ss) in groups 9 do
    IO.println (String.ofList (ss.map fun s => code (verdict s)))
    IO.println (String.ofList (ss.map fun s => code (some (test (SingleInnerBase.rule s)))))
    IO.println (String.ofList (ss.map fun s =>
      code (some (!SingleInnerPath.occurs SingleShadowRho.rho s))))
  let family := (List.range 4).flatMap fun i =>
    Entry.tree i :: ((List.range 5).map fun j => Entry.line i j)
  let mut ss : List (List Entry) := [[]]
  for _ in List.range 3 do
    ss := family.flatMap fun a => ss.map fun s => a::s
    IO.println (String.ofList (ss.map fun s => code (some (meets s))))
    IO.println (String.ofList (ss.map fun s => code (verdict (s.map block))))
""".replace("ROWS", rows)
    r = run(["lake", "env", "lean", "--stdin"], cwd="formal", input=source,
            capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stderr + r.stdout[-420:])
    lines = iter(r.stdout.splitlines())
    hit = "".join("Y" if blocked(x) else "N" for x in sixty)
    assert hit == next(lines)
    assert all(not blocked(((a, Z), (b, Z))) for a, b in ["ab", "ba"])
    print("60 bodies, whole-body exclusions", hit.count("Y"))
    print("leaves lists positive negative undecided whole compressed old")
    for n in range(10):
        w, x, y, z = zip(*map(check_list, lists(n)))
        assert "".join(w) == next(lines)
        for column in x, y:
            assert "".join("NY"[k] for k in column) == next(lines)
        print(n, len(w), *(w.count(k) for k in "YN?"), sum(x), sum(y), sum(z))
    print("length coded-lists positive negative")
    for n in range(1, 4):
        expect = "".join("Y" if any(h >= n-i+1 for i, h in enumerate(seq)) else "N"
                         for seq in product([-1, 0, 1, 2, 3, 4]*4, repeat=n))
        assert expect == next(lines) == next(lines)
        print(n, len(expect), expect.count("Y"), expect.count("N"))
    assert next(lines, None) is None


if __name__ == "__main__":
    compare()
    print("factor-height links later depth leaves steps nodes")
    for n, h, r in [(2, 2, 0), (3, 2, 0), (2, 3, 1)]:
        s = Z
        for _ in range(n):
            s = (s, s)
        qs = (cas(h, s),) + (s,) * r
        program, d, _ = build(qs, 0, False)
        try:
            print(n, h, r, d, leaves(program), *observe(qs, program, d))
        except (TimeoutError, RecursionError) as error:
            print(n, h, r, "UNKNOWN", str(error))
