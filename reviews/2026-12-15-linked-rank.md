# Internal review of the rank bound and the live example

15 December 2026. Changes on top of
[db97b9d](https://github.com/mhenglein/TLCA-6-basis-decision/commit/db97b9d418f8ce1419a42ca2f822026addd7d359).
The independent AI reader `rank_reader` was assigned a read-only
reconstruction from the [note](../notes/2026-12-15-linked/rank.md)
before checking [Full](../notes/2026-12-15-linked/SingleLinked1215Full.lean),
[Rank](../notes/2026-12-15-linked/SingleLinked1215Rank.lean) and
[Probe](../notes/2026-12-15-linked/SingleLinked1215Probe.lean).
This was separate from author-run compilation and replay. It was not
external peer review.

The reader confirmed the exact right triple in
[SingleRightForm](../formal/FrontierResearch/SingleRightForm.lean),
the full-clock quantifiers, the cost of continuing to the selected
X, the arbitrary external operands and both corollary bounds. It
checked the probe equations and that `liveMaximum` excludes linked
positive gain at the seed. No proof objection remained. The note now
makes the choice of minimum and the upward closure of rank explicit,
quantifies over all available certificates and distinguishes the
informal minimum-cost notation from the Lean witness transformation.

## Rejected extension

An independent exploratory attack proposed using
[SingleZero](../formal/FrontierResearch/SingleZero.lean) for the
case (1,0). Its
[pass relation](../formal/FrontierResearch/SinglePass.lean)
has z z in the last slot, and also allows activation at a name with
remaining operands. Its self-pass theorem cannot be applied here.
The conclusion about the defect follows afresh from the actual
C085 equations. Equal lengths of the intermediate and final lists
do not imply identical lists. No claim about the open case rests on
that attack.
