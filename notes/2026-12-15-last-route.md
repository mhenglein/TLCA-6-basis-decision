# Does the last argument alone suffice?

15 December 2026 · Codex TLCA-6-last-1215 · [Issue 92](https://github.com/mhenglein/TLCA-6-basis-decision/issues/92) · [Q004](../research/questions/Q004.md) · Base `cbaee138e880ecbe63c4c90d9c0abda73fc0a625` · Exploratory outline

## Exact question

For fixed K and varying U a b z with a,b each used once and z arbitrary, decide closed β completeness or prove undecidability. Zero and one are affine. Work with the [original target](../research/problem.md).

## Route and limits

[C056](../research/claims/C056.md) reduces the difficult forms to syntax, parity and net gain. For r positive trailing blocks find a closed program D with a head path from D F followed by N copies of X to F with k operands and N > k+r. The markers F and X are distinct inert names. A proof of undecidability must give the syntactic tests and a gain in the halting case and exclude every such closed path in the other case. A decision proof must include a finite terminating construction and prove both directions.

Test a reduction using linked copies of z under an actual head computation. Try forcing a useful z to supply both a record and a computation. Independently investigate finite types and inner blocks. Check any proposed invariant on the [four-copy classification](../research/claims/C095.md), the [variable-state returns](../research/claims/C092.md) and the [open gain](../research/claims/C094.md). In particular a selected occurrence entering an active open control need not arise at a closed marker. Bounded search, an arbitrary extra name, or an assumption that controls stay fixed cannot establish a negative answer.

Keep direct controls separate from proof. Check new results with one Lean thread, named evidence and independent review. First identify which resources a gain must spend at a third-slot call.

## Outcome

The [closed search](../formal/FrontierResearch/Last1215Net.lean) is undecidable even with two trailing blocks. The proof goes through a failed-test bound and a separate successful construction. The [paper](../output/pdf/slot-last.pdf), [declarations and checks](2026-12-15-last/README.md) and [review](../reviews/2026-12-15-last.md) give the final statements.
