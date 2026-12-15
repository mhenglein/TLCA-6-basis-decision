# An arbitrary subtree in the height-four construction

This ordinary proof extends the [height-four construction](2026-12-14-single-height-four.md) for K and U a b z → b z R[z] (a z) z. Let Z be any
nonempty tree on z, independently of its size and shape. Replace
the second leading block F₄[z] by

    R[z] = F₃[z] (F₄[z] Z[z]).

The pair still gives a basis under [closed β](../research/problem.md). The application tree D
over K,U needs just one change in the table of q. Move the prescribed
[4]K at position 59 to position 31. This is possible because the new
gaps 28 to 31, 31 to 35, and 52 to 66 all have the required representations.
The 51 slot still leaves us at 52. Use threes then fours as in the script. The total length stays 118.

Here is the full check of dependence on the shape of R. Keep the
notation of the height-four proof, now interpreting K,U with the new
block. The basic W,H,p and appender calculations are identical, as are
the lengths and positions. The head of R[t] still starts at t t and
receives three more operands. Thus R[J], R[J′] and R[[132]K] have the
same values, as do R[c₈], R[c₆], R[c₄]. At c₂ the left F₃ reduces
to r r = [79]K up to reduction, giving [78]K after the final operand.
Likewise for the t used in the c₈ calculation since t t → [1]r.
In both cases this is still F₂[r] up to reduction.

At c₆ write u = U (K ([66]K)) c₆. Now u u → [2]r gives F₃[u] → r
and F₄[u] → r r → [79]K. Hence R[u] → r ([78]K) → [51]K
regardless of Z. Slot 6 in q c₆ therefore gives r R[u] → [24]K
before slot 7, selecting 31 as claimed. All other control calculations
are unchanged. In particular the [47]K jump still uses slot 49,
and the first four-slot extension is unchanged.

Finally the same self responses imply F₃[q] → v₃, F₄[q] → K v₃,
and likewise for q′ and w₃. Therefore R[q] → v₃ v₃ → K v₃, and
R[q′] → K w₃. Neither uses Z. The change of list and all descents
now use only the verified equations. The exposed lambda proof applies
unchanged. This gives every multiplicity at least 28 for this particular
family, since R has 24 plus the leaf count of Z and the rest contributes
three z leaves. It makes no claim about other arrangements.

The [patch](2026-12-14-single-height-mixed.patch) to the earlier
standalone checker uses Z[z]=z. Generate a separate output file in
ignored storage from the repository root.

```
mkdir -p work
patch -o work/single-height-mixed.py notes/2026-12-14-single-height-four.py < notes/2026-12-14-single-height-mixed.patch
python3 -B work/single-height-mixed.py
```

The [results](../results/single-height-mixed.txt) give a finite check with 11,530
leaves in D, 28 table comparisons, both endpoints and 103,230 rows
in the stack replay. There is no Lean proof of this extension here.
