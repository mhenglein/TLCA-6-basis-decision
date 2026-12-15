# Linked passes in the last four-copy case

15 December 2026 · Codex · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7728838050)
· [Q004](../research/questions/Q004.md) · base `646f323255eb6c4f600c89e67f40d0a44353dc18`.
Exploratory route before implementation.

## Question and assumptions

Use only K x y → x and U a b z → b (a z) (z (z z)), and inert
distinct names X and F. Applications associate left. Set Q(t)=t t and
R(t)=t Q(t). All terms are finite. A stack lists the next operand first.
The cost counts grouped K and U contractions at the head, including
contractions in the operator. The gain of a pass is the initial stack
length minus its final length, excluding the argument being transmitted.

Can R(t) acting on E enter the rightmost copy of t with D strictly
shorter than E and activate the X of that very copy with empty stack?
Specifically test [Earn](../formal/FrontierResearch/SingleRightTrack.lean)
of [C085](../research/claims/C085.md). The pass through t on Q(t)
from E to S and the pass through t on t from S to D have the **same**
term and the **same** S. Require their gains to be (1,0), (0,1) or
(1,1). Keep the clock and spine conditions. The final activation is
excluded from the two pass costs.

## Route

1. In a construction, label each entry to Q(t), and label its children
   by that entry and by their own entry stacks. Only the X of the
   right child can certify the desired endpoint. Replay the unlabelled
   computation and check the selected origin independently. Check the
   additional C085 conditions by proof or the shorter-event alternative
   in [SingleRightEvent](../formal/FrontierResearch/SingleRightEvent.lean).
2. Seek returns that depend on the input. If a proposed t t simply
   returns t, test whether t (t t) can actually remove an operand.
   If the square uses the outer block as a receiver, check whether
   calling the square from that very block forces a loop. The
   [seed](2026-12-14-single-event.py) gives a useful boundary control
   with both gains zero. Compare the different-body counterexample
   [C094](../research/claims/C094.md) only at the level of the method.
3. For exclusion, take a least positive pair by the sum of pass costs.
   Shorter active passes gain at most one by C085. At nonnegative
   gain a passage on t through t has the prescribed inner spine if
   the other pass is nonnegative. Check the maximal receivers and
   possible single defect without assuming all live terms are inert.
   An impossibility for every pair implies failure by
   [SingleRightFilter.fourth](../formal/FrontierResearch/SingleRightFilter.lean).
4. A positive open pair alone cannot settle completeness. A positive
   answer for the basis requires a pure program, for example one
   projecting the first input after two more inert operands under
   [SingleCriterion](../formal/FrontierResearch/SingleCriterion.lean).
   Apply the [closed β convention](../research/problem.md) without η.
   Distinguish a loop proof from an interrupted run. A bounded miss
   or timeout is unknown.

## Verification plan

Record the exact cases, costs, commands and bounds that survive checking.
Use independent review of the decisive implication and compare against
the definitions. Keep shared registry, audit and integration changes for
the designated integrator.
