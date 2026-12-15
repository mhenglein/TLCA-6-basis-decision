# Internal review of the loop and neutral-walk results

15 December 2026 · new files after
[dd88fc5](https://github.com/mhenglein/TLCA-6-basis-decision/commit/dd88fc5f1f9b637b14788ee305a2fa8f55779202).
The independent AI reader `tower_reader` read [C085](../research/claims/C085.md),
[notation](../notes/2026-12-15-linked/README.md) and the
[argument](../notes/2026-12-15-linked/second.md) before opening Lean.
It reviewed [Loop](../formal/FrontierResearch/SingleLinked1215Loop.lean)
and [Tower](../formal/FrontierResearch/SingleLinked1215Tower.lean)
read-only. This was an internal reading, separate from the author's
build checks and from any external peer review.

The reader confirmed that the loop argument covers arbitrary additional
operands including their own X occurrences. It checked the positive
step needed for descent, the receiver example and the live control.
It found no proof gap or counterexample. For the second argument it
checked the shared stacks, the distinction between equal heights and
identical lists, the gain and deadness requirements, the strict sum of
costs, and the no-earlier-event hypothesis.

## Qualifications

The reader requested three clarifications. The argument now defines B
as the least syntactic closure, gives the formal activation comparisons
beside the informal minimum-cost notation, and separates the auxiliary
`neutralHead` observation from the conditional exclusion. The comparison
in `Direct` does not prescribe the stack of its neutral walk.

No dissent remains on these two lemmas. Excluding the residual cases
for every first event is a separate open obligation.
