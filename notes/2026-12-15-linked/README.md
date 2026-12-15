# The linked passes cannot have positive total gain

15 December 2026 · [Scope](../2026-12-15-linked-route.md)
· [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7728838050)
· [C085](../../research/claims/C085.md)
· base `646f323255eb6c4f600c89e67f40d0a44353dc18`.

**K and U a b z → b (a z) (z (z z)) are incomplete for closed
β-conversion.** No program using just these two rules represents
λf x y.f. For distinct inert names F and X, a closed program
can send F followed by n copies of X to F with m operands
exactly when n ≤ m+1. Together with [C080](../../research/claims/C080.md)
this settles all bodies with a and b once each and z four times.
Exactly 22 give bases and 1,238 do not. [Q004](../../research/questions/Q004.md)
at arbitrary multiplicity stays open.

* [Result, example and proof guide](answer.md)
* [Last exclusion for every chain length](soft.md)
* [Lean statements](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean) and
  [literal β statements](../../formal/FrontierResearch/SingleLinked1215Sharp.lean)
* [Which input and output counts occur](net.md) and
  [Lean proof](../../formal/FrontierResearch/SingleLinked1215Net.lean)
* [Exact census](census.md), [decision test](../../formal/FrontierResearch/SingleLinked1215Catalogue.lean)
  and [all 1,260 verdicts](../../results/linked-census.tsv)
* [Reproduction](#scoped-verification)

The earlier notes describe intermediate results in the order
they were obtained. Questions about this last body in those
snapshots are resolved by the proof above.

| Stage | Argument |
| --- | --- |
| First-event tests | [Clock](clock.md), [loops](second.md) and [rank](rank.md) |
| Maximal passages | [Comparison](comparison.md), [square](balance.md) and [cancellation](cancel.md) |
| Last contact | [Corner](contact.md), [pivot](regular.md) and [constant ending](constant.md) |
| Remaining receiver | [Occurrence](variable.md), [two inputs](inner.md) and [layers](layers.md) |
| Exclusion | [Three phases of K, two neutral walks and the final descent](soft.md) |
| Consequences | [Sharpness and checked counts](census.md), [closed tests](net.md) |

## Problem

Take finite applicative trees on K, U and two inert names X and F.
The only head contractions, including contractions in the operator, are

    K a b   → a
    U a b z → b (a z) (z (z z)).

Write Q(t) = t t and R(t) = t Q(t). Application associates left.
A pass of p on x from E to D starts at p x with stack E,
next operand first. It stops at a copy of that x with stack D,
before inspecting that copy. Other copies may run. The gain is
|E| − |D|. The cost counts grouped contractions. An activation of t
on D must reach bare X from an occurrence **in t**, with no remaining
arguments. This is the origin convention of [Pass and Walk](../../formal/FrontierResearch/SingleFollow.lean)
and [Active](../../formal/FrontierResearch/SingleFollow.lean).

In the [linked event](../../formal/FrontierResearch/SingleRightTrack.lean),
t passes Q(t) from E to S in i steps, then t passes t from **that S**
to D in j steps. The selected rightmost t activates on D. Both gains
are nonnegative, at least one is positive, and each is at most one.
Keep the clock and spine conditions of `Earn N`, where i+j < N.
If any event exists, the well-ordering of the natural numbers supplies
a first event minimizing i+j globally, across all terms and stacks. The final activation cost is
outside this sum.

## Strict containment

**Proposition 1.** Suppose the two linked passes above exist, even
without the clock, spine or activation. If their total gain is positive
and |D| ≤ |S|, every head reduct of Q(t) and
every head reduct of R(t) contains t as a proper syntactic subtree.
The same holds after any common preparation of t by the relation
`Shrink` below. In particular a square returning t rules out this pair
for all stacks.

**Proof.** Track a route to one occurrence of a target x in a term p.
A hit takes the whole current term with the prescribed stack. A left
edge pushes the sibling. A right edge passes that sibling through the
operator and continues from its exact output stack. At nonnegative
gain either the route has hit the root, or a head contraction leaves
such a route with the same starting and ending stacks. To see this,
a hit strictly up the operator spine would have a longer ending stack.
For K the retained operand survives and a pass into the erased operand
is impossible. For U the defining walk in the contractum supplies the
new route to the chosen operand. A step in the operator either advances
the left route or removes the first step of its pass. If we bound each
right-edge pass cost by N, this argument preserves that bound. The [clock test](clock.md) separately tracks the sum of the costs
and proves it falls by exactly one.

For positive total gain the route in R(t) can never hit the root.
For Q(t) the second pass gives the same argument unless Q(t) reaches t.
A return Q(t) →* t itself prevents any positive pass of t on t.
If Q(t) returns t, use `pack` on that particular path and `transport`
on the first pass with its operator and stack fixed and operand Q(t)
prepared to t. This is the argument of `returns`. Here
`Shrink` allows a head step followed by more preparation, or preparation
separately in both children, with leaves unchanged. A pass survives
preparation of its operator, operand and each stack item. Its output
stack is prepared pointwise, so its length is unchanged. Indeed,
determinism lets a pending head step either disappear in the preparation
or synchronize with one step on the prepared side. All remaining pass
cases transport the defining walks recursively. The induction is on
the old cost, with a subsidiary induction on the walk's row. Thus the
first pass too would have nonpositive gain. This contradicts the sum.
Separately, in `prepared`, transport both passes under a common
preparation of the underlying term t, carrying the
first output into the second input. Apply the result just proved. ∎

Lean [SingleLinked1215](../../formal/FrontierResearch/SingleLinked1215Base.lean) gives `advance`,
`stored`, `sync`, `transport`, `returns`, `square`, `linked`, `prepared`
and the necessary condition `necessary`. The [transport lemmas](../../formal/FrontierResearch/SingleLinked1215Prepare.lean)
also preserve activation and bound the new costs by the old ones.
There is no claim that the spine stays unchanged.

## A positional obstruction

**Proposition 2.** In a first event at least one of the following
two searches must fail to find a certificate, even with unlimited time.

- A head reduct of Q(t) with upper bound zero for routes to t.
- A head reduct of R(t) with upper bound zero for routes to Q(t).

Here a certificate for target x in p with bound d is the following
inductive test `Cap x p d`. An absent target permits any bound.
If x has no proper occurrence, zero suffices. For an application v w,
also allow a hit at the root if it equals x, which requires d ≥ 0.
Check v at d+1 and w at d−1. When v is U a, check w at d+1 instead.
When v is K a, omit w altogether.

**Proof.** For the individual pass of strictly positive gain, the route
from the root through its right child persists along the proposed head
path. Each new right-edge pass costs at most the initial individual
cost. The remaining route followed by the given activation (including
the second pass if needed) gives activation of the operand of that edge.
By [C085's trace theorem](../../formal/FrontierResearch/SingleRightEvent.lean)
each such edge gains at most one, or there is an event strictly cheaper
than i+j. A left edge loses one. Passing through U a loses one, and
K a cannot pass its argument. Summing along the route proves the bound,
including zero for a root hit. Thus the certificate for the positive
pass contradicts minimality. ∎

For example, the test gives bound one on U x, and zero on
R(U x) = U x ((U x) (U x)). Hence the endpoints Q(t) →* R(U t)
and R(t) →* R(U Q(t)) together preclude a first event at t.
The proof allows a cheaper event at a different term. These two
paths are hypotheses of `paired`. The concrete paths below are
computational checks.

Lean [SingleLinked1215Score](../../formal/FrontierResearch/SingleLinked1215Score.lean) gives
`score`, `shorter`, `descend`, `paired` and `reduction`. The latter is
**conditional**. Finding both certificates for every live unguarded t
satisfying Proposition 1 would exclude all events by descent, and hence
exclude this basis by [C085's filter](../../formal/FrontierResearch/SingleRightFilter.lean).
We have no such universal certificate. Head evaluation can diverge.
These results concern the one fixed rule above. The
[closed β convention](../../research/problem.md) excludes η.
An open event alone would not prove closed completeness.

## Controls and limits

[controls.py](controls.py) independently walks the unlabelled head
paths as syntax DAGs and checks the origins against the existing
[tagged evaluator](../2026-12-14-single-event.py). It tests the seed,
mixed, middle of width 11 and both loss examples at width 18.
Each head path is limited to 2,000 steps and each activation run to
500,000. A timeout is unknown. These are measured examples.
In particular the seed returns t, mixed and middle lose strict
containment in Q(t), and both loss examples reach the displayed
R(U x) endpoints. The last two keep the subtrees in Proposition 1.
The external K example gains twice but gets X from its stack.
The failed origin condition is also proved by `external`.

The later argument does not require a universal certificate
for the two positional obstructions above. It follows the actual
passages through the last triple.

## Scoped verification

From the repository root with Python 3.12 and the pinned Lean 4.33.1
available through elan, run

```sh
python3.12 -B notes/2026-12-15-linked/verify.py
```

This [check](verify.py) compares the [control output](../../results/linked-controls.txt)
and [closed witnesses](../../results/linked-net.txt),
builds only the import closure in a new temporary directory using one
Lean thread, compares [all 702 axiom lists](../../results/linked-axioms.txt),
checks every verdict against an independent preorder enumeration
and calls `leanchecker --fresh SingleLinked1215Net`.
See the [final verification record](../../reviews/2026-12-15-linked-net.md)
for revisions, source hashes, the exact audit and remaining integration steps.

The first version of the script missed the bare
`import FrontierResearch` and failed building `Parallel`. The repaired
import scan includes it. The endpoint labels were then clarified and
the controls rechecked. See the independent readings of the
[containment tests](../../reviews/2026-12-15-linked-position.md),
[loop and chain tests](../../reviews/2026-12-15-linked-tower.md),
[rank test](../../reviews/2026-12-15-linked-rank.md),
[comparison](../../reviews/2026-12-15-linked-comparison.md),
[square and receiver tests](../../reviews/2026-12-15-linked-balance.md),
[cancellation and the two cases](../../reviews/2026-12-15-linked-cancel.md),
[the exceptional contact](../../reviews/2026-12-15-linked-contact.md),
[the pivot exclusion](../../reviews/2026-12-15-linked-regular.md),
[the constant ending](../../reviews/2026-12-15-linked-constant.md),
[the choice of occurrence](../../reviews/2026-12-15-linked-variable.md),
[the two-input argument](../../reviews/2026-12-15-linked-inner.md),
[the receiver actions](../../reviews/2026-12-15-linked-layers.md),
[the final exclusion](../../reviews/2026-12-15-linked-soft.md),
[the census and audit correction](../../reviews/2026-12-15-linked-census.md)
and [the net bound](../../reviews/2026-12-15-linked-net.md).

The comparison work followed these short proof plans.

- [Cost and clocks](clock-route.md) and [guarded terms](guard-route.md)
- [Peak composition](peak-route.md), [blocked inputs](press-route.md)
  and [uniform erasure](erase-route.md)
- [Shared receiver](compare-route.md) and [grade zero](fence-route.md)

The [public Lean import](../../formal/FrontierResearch/SingleLinked1215.lean)
covers all 80 proof files. The [project audit](../../formal/AxiomAudit.lean)
includes all 702 theorems. Run `python3.12 -B scripts/check_formal.py`
from the repository root for the combined kernel replay. The earlier
review hashes refer to the worker revision before the import paths changed.
