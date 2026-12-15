# Internal review of the two ordinary cases

15 December 2026 · continuation of
[f463547](https://github.com/mhenglein/TLCA-6-basis-decision/commit/f4635473ec06be777d310f83c743993db3714ec2).

A fresh read-only internal AI reader, `regular_read`, reconstructed
[the argument](../notes/2026-12-15-linked/regular.md) before checking
the [pivot](../formal/FrontierResearch/SingleLinked1215Pivot.lean) and
the new modules through
[Regular](../formal/FrontierResearch/SingleLinked1215Regular.lean).
The reconstruction led from a neutral self pass to a landing at
R(v) with v reducing to U x, then the special descent, the uniform
end of the chain and the contradiction using the series of peaks.

The reader found no mismatch in the cost bounds. In particular,
`twoLevels` strictly decreases the budget, transporting two walks
does not increase their cost, and the three costs at a crossing
sum to less than N. The proof supplies the uniform end before
invoking the conditional lemma that uses it.

The reader stressed two restrictions, retained in the statement
and conclusion. The two ordinary exclusions need all three minimality
conditions, including absence of cheaper contacts. `CornerTest`
is still a hypothesis. This checkpoint therefore leaves the linked
question open. It does not change the earlier general undecidability
result for TLCA 6.

The reader ran no tests. I ran the separate
[clean check](../notes/2026-12-15-linked/verify.py) through
`SingleLinked1215Regular`. The controls matched, 222 modules built,
the [434 axiom lists](../results/linked-axioms.txt) matched and
fresh kernel replay passed. This is internal review only.
