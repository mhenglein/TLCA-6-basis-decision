# Internal review of cancellation and the two cases

15 December 2026. Worker changes above
[50e6a5e](https://github.com/mhenglein/TLCA-6-basis-decision/commit/50e6a5e183af079bad7fc075417df858bf4d0798).

The independent, read-only AI reader `payreader` compared
[C085](../research/claims/C085.md), the [proof](../notes/2026-12-15-linked/cancel.md)
and the Lean chain through
[Pivot](../formal/FrontierResearch/SingleLinked1215Pivot.lean).
It found no substantive mismatch. In particular it checked these points.

- `cancel` keeps the very same first operand and the exact cost of
  the first certificate. The lift case removes a positive prefix
  before charging the encounter. Thus the sum of the two certificate
  costs can be as large as N.
- As now explained in the proof, `Source` in `pay` establishes
  liveness without a budget. `priceLast` uses `foldCost` and the
  determinism of the entire activation to recover the bound.
- The two exclusions in `SplitTest` remain open hypotheses. The
  conditions `DoubleZero`, `Pivot` and `Turning` supply necessary
  configurations in the indicated cases. No new closed β result
  follows without an additional argument.

The author ran the [clean check](../notes/2026-12-15-linked/verify.py)
separately. Controls matched, 206 modules built, all
[331 axiom lists](../results/linked-axioms.txt) matched and fresh kernel
replay passed. This is internal review, separate from external peer
review.
