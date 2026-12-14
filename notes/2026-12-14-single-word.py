"""Finite falsification controls for the word exclusions. Use literal U only."""
from collections import Counter
from itertools import product
from runpy import run_path
import re

lib = run_path("notes/2026-12-14-single-direct.py")
put, subst, pad = (lib["lib"][x] for x in ("put","subst","pad"))
programs = lib["programs"]


def make(left, word, right):
    mid = "x"
    for ch in word:
        mid = ("t", mid) if ch == "L" else (mid, "t")
    return put("b", *left, mid, "t", *right)


def score(word):
    n, minimum = 0, 0
    for c in word:
        n += 1 if c == "L" else -1
        minimum = min(minimum, n)
    return None if minimum < 0 else n


def group(left, word, right):
    d = score(word)
    if not d:
        return "bare"
    if d > len(right)+1:
        return None
    if left[:2] == ("t","t") and word.endswith("D"):
        return "lastD"
    if all(p == "t" for p in left) and re.search(r"DD(?:D|LD)*$", word):
        return "endDD"
    return None


def stop(rule, p, args):
    stack = list(reversed(args))
    for _ in range(48):
        while isinstance(p, tuple):
            p, z = p
            stack.append(z)
        if p == "K" and len(stack) >= 2:
            p = stack.pop()
            stack.pop()
        elif p == "U" and len(stack) >= 3:
            p = subst(rule, {"t": stack.pop(), "b": stack.pop(), "x": stack.pop()})
        else:
            return p, len(stack)
    return None


def check(rule, mode, counts):
    for n in range(1, 5):
        for p in programs(n):
            normal = stop(rule, p, [])
            act = stop(rule, p, ["Z","Y","W"])
            for tail in [(), ("f",), ("f","f"), ("K","f"), ("U","K","U")]:
                counts["traces"] += 1
                out = stop(rule, p, ("X", *tail))
                if out is None:
                    counts["UNKNOWN"] += 1
                    continue
                if out[0] != "X":
                    continue
                counts["visible"] += 1
                if out[1] == 0:
                    counts["bare"] += 1
                    assert tail != ("f","f")
                if mode == "bare":
                    if out[1] == 0 and tail:
                        assert normal in [("K",0), ("U",0)]
                elif normal != ("U",0):
                    if act is None:
                        counts["action_UNKNOWN"] += 1
                    else:
                        assert act[0] == "Z" and act[1] >= 1


def main():
    for j in range(12):
        for letters in product("LD", repeat=j):
            word = "L"+"".join(letters)
            reduced = word
            while "LD" in reduced:
                reduced = reduced.replace("LD","")
            assert score(word) == (None if "D" in reduced else len(reduced))
    print("4095 scores agree with independent cancellation")
    groups = {k:Counter() for k in ("bare", "lastD", "endDD")}
    tt = ("t","t")
    for word, left, right in product(
            ["LD","LDD","LLDD","LDDLLL","LLD","LLLD","LDLLD","LLLDD",
             "LLLDDLD","LLLLDDD","LLDLDDL","LLLDLD"],
            [(), ("t",), ("t","t"), ("t","t",tt), (tt,)],
            [(), (tt,)]):
        mode = group(left, word, right)
        if mode:
            groups[mode]["rules"] += 1
            check(make(left, word, right), mode, groups[mode])
    keys = ["rules","traces","visible","bare","UNKNOWN","action_UNKNOWN"]
    print("mode", *keys)
    for mode, counts in groups.items():
        print(mode, *(counts[k] for k in keys))

    # The stronger dichotomy fails just outside its hypotheses.
    for m, word in [(1,"LLD"), (0,"LDL"), (1,"LDL"), (2,"LDL")]:
        rule = make(("t",)*m, word, ())
        p = put("U","U",pad("K",m))
        hit = stop(rule, p, ("X","K","f","f"))
        other = stop(rule, p, ("X","f","f"))
        assert hit and hit[0] == "X" and other and other[0] == "f"
        print("outside", m, word, hit, other)


if __name__ == "__main__":
    main()
