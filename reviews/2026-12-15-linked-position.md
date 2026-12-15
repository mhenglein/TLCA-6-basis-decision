# Internal review of the linked-pass obstruction

15 December 2026 · base `646f323255eb6c4f600c89e67f40d0a44353dc18`.
The independent AI reader `position_reader` first read
[C085](../research/claims/C085.md) and the [argument](../notes/2026-12-15-linked/README.md).
It then checked the two standalone Lean sources, imported definitions
and controls read-only. This was an internal review, with no external peer
review or second execution by the reader.

The reader accepted strict containment with the two actual passes,
positive sum and nonnegative second gain. It confirmed that the first
pass uses the R(t) certificate for target Q(t), and the second uses the
Q(t) certificate for target t. It checked that the score bound needs
an actual entry with an active continuation. It found no implication
from the existence of the test to a universal decision procedure.

## Objections and resolution

- The reader questioned whether preparation of Q(t) to t followed from
  `prepared`. In fact `returns` applies `pack` and `transport` to that
  particular path. The text now separates this step from `prepared`,
  which transports both passes under a common preparation of t.
  No clock, cost, spine or activation transport is assumed.
- The reader asked for explicit scopes for every reduct and the
  minimum. The revised propositions state the two linked passes and
  minimize the sum of their costs across all events by well-ordering.
  The formal `reduction` instead uses strong induction on a strict bound.
- The reader pointed out that `paired` assumes two head paths. The
  text now states this separately from the measured controls. We also
  replaced the ambiguous endpoint label in the two loss controls with
  the distinct trees R(U t) and R(U Q(t)), and reran the checks.

No mathematical dissent remains on these two implications. The
universal hypothesis in `reduction` remains unproved.
