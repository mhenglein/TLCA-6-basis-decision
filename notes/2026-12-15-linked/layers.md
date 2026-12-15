# A finite chain of possible receiver actions

15 December 2026 · [previous exclusion](inner.md) · [proof plan](switch-route.md)
· [formal conclusion](../../formal/FrontierResearch/SingleLinked1215ForcedLayers.lean).

Use the [same two rules and stack convention](README.md).
Write z = Q(V), Y = U x z and B = x Y. The
[remaining branch](variable.md) gives a live x, a dead,
unguarded z which does not act as K, and R(x) > R(Y).
Comparisons refer to activation costs, allowing a change
of lists. It gives two neutral passes at Y with activation
and no tier at R(Y) on the original input within the cost
of the two passes.

Work at the cutoff N from the previous exclusion, with no
earlier Earn or Encounter and the shield at N−1. A tier is
a peak with an activated target, within the stated cost. A
source is a neutral walk followed by a fold on its output.
A fold consists of head steps and neutral walks through triples
with the actual matching lists. A dead term admits no activation
from its own occurrences of X on any list.

**Necessary condition for this branch.** There are finitely many terms
c₀,…,cₘ, with m ≥ 1 and cₘ = z, such that for every a,

    c₀ a     →* K a
    cᵢ₊₁ a   →* U (cᵢ a) (R(a)).

Also R(B) a →* K a for every a, R(B) is dead, and
Q(Y) →* B. These are head reductions. In particular the
display describes actions after supplying an operand.
It asserts no equality of the operators by η.

There is a neutral walk into R(Y) **before** a pair of
neutral passes at Y. The walk and the pair cost strictly
less than N−1, omitting the final activation as before.
In the first pass, z passes x Q(Y) maximally from the
actual leading R(Q(Y)). Then x is neutral on Q(Y).
In the second, z passes B maximally from R(Y) and x
is neutral on Y. This does not yet exclude a chain of
positive length. The remaining condition is `LayerTest`.

## 1. Remove the source assumption

[Layers](../../formal/FrontierResearch/SingleLinked1215Layers.lean) and [Change](../../formal/FrontierResearch/SingleLinked1215Change.lean).
Take a maximal pass by p on h from w,E to S where w
is in a wall but p h w is clear of it. Suppose the selected
h activates on S. Below the usual event and encounter bounds
one of the following holds.

1. p acts as K, is dead and E=S.
2. There is a last lift. The term p h w folds to R(q),
   a neutral walk then enters q on S, and q →* h.
3. p is the end of a nonempty chain as above, R(h) acts
   as K and R(h) is dead.

The previous [two-way test](cancel.md) had a source at p h w.
That hypothesis excludes the third case. Indeed pressing
the peak against the wall folds to h on S. Transporting
the source there makes R(h) live.

For the general statement induct on pass cost. The steps,
primitive K and terminal triple are as before. A terminal
maximum gives the last lift by pressing the prefix against
the blocked operand. Bare U is itself blocked after the two
applications, and U with one slot cannot be maximal.

On the inner route let p = U c d. Both passages are maximal.
The receiver d is maximal on c h with R(h),w at the front.
[Cancellation](../../formal/FrontierResearch/SingleLinked1215Cancel.lean) keeps w first
for the maximum by c and gives a fold to c h w.
Apply induction to that maximum. A last lift propagates
back along the fold.

If c acts as K then R(c h) cannot be plain, since it reduces
to the live h. The [uniformity lemma](../../formal/FrontierResearch/SingleLinked1215Uniform.lean)
makes d act as K or U, retaining the actual pass at that
primitive. K gives case 1. With U the reduced computation is

    p h w  →*  R(h) (c h w) R(w).

Apply induction to the shorter maximal pass by R(h), now
with R(w) blocked. Case 1 gives a first layer above c.
A last lift extends by c h w →* h. The third case would make
R(h) a chain and R(c h w) act as K. Prepare all copies of
c h w to h in the reduction R(c h w) K →* K K. Step
synchronization gives R(h) K →* K K. But its outermost
layer gives a U pair as the head result, impossible by
determinism.

If c is itself a chain and R(h) acts as K then c h a →* h
for every a. Indeed each layer sends the computation to
R(h) (cᵢ h a) R(a), which selects the preceding layer.
The base K returns h. Thus R(c h) is again live and the
same uniformity lemma applies. If d acts as K, keep the
chain of c up to the initial head steps. If d acts as U,
add one layer. This proves the three-way test `payThree`.

## 2. Excluding the last lift at B

[LastReturn](../../formal/FrontierResearch/SingleLinked1215LastReturn.lean).
Apply the test to the self pass at Y. Its activation
and the preceding neutral entry give R(Y) ≥ Q(Y)
and R(Y) live. The terminal is too slow. On the inner
route x cannot be maximal on Y since it is live and
the first slot has the comparison with R(Y). Thus x
is neutral, z is maximal on B with R(Y) first, and
R(Y) > B. The application z B R(Y) is clear of the
wall of Y as a positive head reduct of the live Q(Y).
Case 1 is already excluded by [the clock test](variable.md).

Suppose there is a last lift. We have a fold from
Q(Y) to R(q), starting with a U step, a neutral walk
to q and q →* B. The fold and walk cost at most the
part of the self pass before the neutral calculation by
x, by determinism of the cost of reaching bare X. It
follows that R(Y) > R(B), by preparing all copies of q
in R(q). Neither a head return from B to Y nor a return
using an intervening lift is possible. In the first case
the triple comparison would be strict against itself.
In the second, the last lift would imply B ≥ R(Y)
against R(Y) > B.

Prepare the walk to one on B. Its output need only be a
preparation of the old output. Prepare the following neutral
pass and its activation on this new list too. Apply
[the neutral descent](balance.md) with the clear first slot
and these clocks. The self pass at Y supplies calmness at Y
from the smaller shield. Here are the steps of `insideLast`.

* A landing at U Y contradicts the incoming neutral walk
  after transporting it to the unary head.
* At the first neutral receiver, use the band argument
  with R(Y) blocked. The possibilities are a return to Y
  or a triple on a unary head. The K head would also
  return to Y. Hence the landing prepares to A = R(U Y).
* A last lift before that neutral receiver, followed by
  the landing fold, would give two successive walks after
  preparation to A, excluded by [noUnarySquare](../../formal/FrontierResearch/SingleLinked1215TwoLevels.lean).
  Thus x has the [uniform ending](regular.md), since it is
  live. Any lift in the entire landing fold gives the same
  contradiction. Consequently B prepares to A.

Now return to the **original** walk to q. Since q prepares to A,
the [forced first pass](../../formal/FrontierResearch/SingleLinked1215Return.lean) into Q(q)
is maximal. This gives a tier at R(q). Pull it back through
the original fold to obtain a tier at Q(Y) on the original
input of the self pass, within its cost. A lift blocking
this pullback would make an earlier encounter.

The first zero, by Y on Q(Y), now forces a tier at R(Y).
At a terminal, the ending walk cannot be neutral before
the tier at Q(Y), so the prefix is maximal. On an inner
route, x is live and thus neutral before the tier.
Its uniform ending gives a tier on x Q(Y) by
[regularTier](../../formal/FrontierResearch/SingleLinked1215Regular.lean). Join with
the maximal receiver's peak and undo the U step. Either
way the tier costs at most the sum of the two zeros,
a contradiction. This excludes case 2 without assuming
z eligible. Case 3 gives the claimed chain and the test
on R(B). In particular Q(Y) → z B R(Y) →* B.

## 3. Recovering the additional walk

[ForcedLayers](../../formal/FrontierResearch/SingleLinked1215ForcedLayers.lean).
The outermost layer seen from z gives

    Q(z) →* U (cₘ₋₁ z) R(z).

The path is nonempty, since z is smaller than R(z).
Its first reduct is in the wall of z. By the
[cycle lemma](../../formal/FrontierResearch/SingleLinked1215Loop.lean), no term in
that wall can reach bare X, even with supplied arguments.

The source at R(V) moves to t (y z) R(z), with y →* U x.
The actual maximal pass by guarded t on y z begins with
R(z). This operand is blocked and the application is clear
by its activation. Hence [lockedFold](../../formal/FrontierResearch/SingleLinked1215Pivot.lean)
gives a fold to R(y z) and a neutral walk to y z.
Transport the source through the fold, preparing the walk
and activation on the resulting lists. Prepare the two
successive walks simultaneously to the subject Y. They
force two zeros at Y on the exact output of the first
walk, by [twoWalks](../../formal/FrontierResearch/SingleLinked1215Prepare.lean).
The peak after the maximum by t costs at least one step,
so the walk and pair fit strictly below N−1.

Finally R(Q(Y)) prepares to R(B), so it is dead.
The first zero cannot be terminal. On the inner route a
maximum by live x would imply a neutral walk on Q(Y),
again making R(Q(Y)) live. Thus x is neutral and z
maximal. The self pass has the same split as in section 2.

This leaves an unbounded number of layers. Neither an
exclusion for all lengths nor a positive linked example
follows here. The closed β implication in `closedByLayers`
is conditional.
