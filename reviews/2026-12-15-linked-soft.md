# Independent internal review of the linked-pass exclusion

15 December 2026 · continuation of
[1e575c1](https://github.com/mhenglein/TLCA-6-basis-decision/commit/1e575c1b4cd8d65b1ca4ad144c2d483df750d69d)
· [answer](../notes/2026-12-15-linked/answer.md)
· [final proof](../notes/2026-12-15-linked/soft.md).

## Mathematical reading

The independent AI reader `linked_reconstruction` read the answer
and mathematical note first. It reconstructed the reduction from a
positive pair to the two zeros, K cycle, preparation, contact test
and band descent. It then checked the actual strict budget and common
lists in `SecondCase`, tier transfer in `quietSecond`, the three U
cases in `SoftBare`, and the induction in `noFedPass`. It found no
counterexample or apparent cost or list mismatch.

I checked a discrepancy in the reconstruction. Its summary omitted
the U in the exact-triple alternative. The note and
[Lean definition](../formal/FrontierResearch/SingleLinked1215NoSource.lean)
both require W →* R(v) **and v →* U Y**. I made the unary head
and its use at W explicit. The reader also requested clarification
of the smaller cutoff, the activation comparisons, the syntactic
status of KForm and the prepared endpoint. I clarified all four.
The original middle list is literally shared. Preparing a run may
change an endpoint and requires transport of the continuation.
In particular the two walks in each Feed2 share their actual list.

## Formal scope

A separate AI reader, `linked_scope`, checked the original problem
convention, C080, C085, the body and name order, ordinary β without η,
the activation requirement and the
[exported statements](../formal/FrontierResearch/SingleLinked1215Conclusion.lean).
It checked the use of the cutoff in `noSecond` for circularity and
found no hidden size bound or persistent hypothesis. It confirmed
that the pure program assertion uses the two directions of
[exact_test](../formal/FrontierResearch/SingleProbe.lean), with
`closed` excluding both inert names. The shape theorem uses the
[prior reduction](../formal/FrontierResearch/SingleFourth.lean).
The numerical count in the argument at this checkpoint is elementary
arithmetic separate from the formal equivalence.

Both readers noted the in-progress, uncommitted state. The scoped
README now reflects the result. The root README, C080, C085, Q004
and other shared records remain for the integrator. I also separated
the middle-copy control from the activated rightmost example.

## Verification and limits

I ran the [scoped command](../notes/2026-12-15-linked/verify.py)
on the proof sources at this checkpoint with Lean 4.33.1, one
thread. The controls, fresh build of the 253-module import closure,
[643 audit entries](https://github.com/mhenglein/TLCA-6-basis-decision/blob/7d383da167d5a3a5ff8172fa9fc653122fa8dfca/results/linked-axioms.txt) and
`leanchecker --fresh SingleLinked1215Conclusion` passed.
160 declarations needed no axioms, 19 used only `propext`, and
464 used only `propext` and `Quot.sound`. The subsequent
[census review](2026-12-15-linked-census.md) found that one of
these entries named `Change` in place of `Change.erased`. It fixed
the scanner and rechecked all theorems. Neither declaration uses
axioms, so the totals are unchanged. The registry check and
49 infrastructure tests passed. Only prose changed in this proof
package after the replay. The readers ran no builds. Their reviews
are scoped readings, separate from the kernel check and external
peer review.

The statement is for K with the displayed ternary body. The finite
corollary fixes which binder occurs four times. The general Q004
decision problem remains open. No η variant is proved.
