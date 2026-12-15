# Which copy can a contact select?

15 December 2026 · [C085](../../research/claims/C085.md)
· [preceding result](constant.md) · [proof plans](variable-route.md)
and [the dead receiver](dead-route.md)
· [formal conclusion](../../formal/FrontierResearch/SingleLinked1215Dead.lean).

Use K a b → a and U a b z → b (a z) (z (z z)). Put Q(p)=p p,
R(p)=p Q(p). Count grouped head contractions. A maximal pass
removes one operand, and a neutral pass removes none in total.
The output list can change. All activations end at bare X supplied
by their indicated term. The comparisons ≥ and > on terms compare
activation costs, allowing new lists, as in [the comparison](comparison.md).

## Result

Suppose the [two linked passes](README.md) have positive total
gain with the required final activation. Take the conditions in
[the preceding result](constant.md), including a guarded t, a Shift,
a Corner and its neutral self test on x with R(x) live. The cutoff
N can be chosen so that there is no earlier Earn or Encounter and
the shield of the preceding result holds at N−1. Here a shield at
n excludes the indicated contacts with a fast square when both the
self test and the contact cost **strictly less** than n. It is
not assumed at N.

Write V=v t, where v reduces to U y and y reduces to U x.
We have a peak from V on S to x on D of cost k followed by activation.
The corner receiver R(y) reduces to U x Q(y). The branch with
y reducing to K x was excluded in [the preceding result](constant.md).
If condition 1 fails then condition 2 holds.

1. **Inner occurrence.** There is a neutral walk into R(x V),
   followed by two zero passes at x V, then a neutral pass by
   x on V, ending on S. Together with the peak, the cost is
   below N. In particular x cannot have a [uniform ending](regular.md).
2. **Trailing triple.** The route via R(V) must push Q(V) to
   select the first V. Hence S=Q(V),E for some E. There is a source
   at R(V) on E of cost less than N−k in the sense below.
   Set z=Q(V) and Y=U x z. Then
   - z is dead and unguarded, and it is false that z a reduces
     by head steps to K a for every a.
   - R(x)>R(Y). Each activation of R(x) gives a strictly cheaper
     activation of R(Y), possibly on a different list.
   - There are two zero passes at Y costing together less than
     N−1, with activation. On their actual input there is no
     peak from R(Y) of cost at most the sum, followed by activation.

Two zero passes at p mean a neutral pass by p on Q(p) and a
neutral pass by p on p starting on the **exact** output of the
first. The pair does not give a positive event. The two
alternatives exhaust the possibilities classically. The Lean
theorem uses the implication stated above.
The remaining test is `RemainingTest`. In particular this argument
does not decide the case of a dead, unguarded receiver that
changes its action with its operand.

## 1. Two ways to reach the final peak

[Variable](../../formal/FrontierResearch/SingleLinked1215Variable.lean).

A source at p on E is a neutral walk into a term q followed by
a fold from q to p ending on E. A fold uses head steps and neutral
walks through triples, with the actual lists. Count both the walk
and the fold. A peak at p on E with activation is impossible if
the combined cost is below N. Indeed the last neutral lift in
the fold would give an earlier encounter, after pulling the peak
back over the final head steps. If there is no lift the original
walk gives the encounter.

The shift gives a walk on Q(t) ending at the input of the
journey. Strip the journey as in [the contact proof](contact.md).
Fire one U step. This gives a source at R(y) V R(t). The
square of t was at least as fast as R(x), and folds preserve
this comparison. The journey ends at a clear application, so
the term just reached, and its head reduct U x Q(y) V R(t),
are outside the wall of t. The operand R(t) is in that wall.

Join the two corner peaks with t applied. This gives the peak
from V to x. The receiver U x Q(y) passes V neutrally from
R(t),E₀ to S before that peak. The cost of the source, receiver
and peak together is below N. The preparation of the receiver
uses head steps counted against the actual pass.

For an inner choice, x cannot be maximal on V before the peak.
It is live, and a maximal pass just before a peak would make
it dead by `plainOnPeak`. Thus x is neutral and Q(y) maximal
on x V. The latter supplies two consecutive neutral walks ending
on the exact input of x's pass. Indeed Q(y) reduces to U x y,
where y can only lose one. The maximal route must use the terminal
triple of x V, with a neutral walk into x V. The prefix acts on
that triple by y (x (x V)), which reduces to a two-slot U with
live first slot x. Its maximal passage forces a preceding walk
into R(x V) by `firstLive`. Both walks together cost less than
the original maximum. The second therefore uses two zeros by
`twoWalks`. In particular the walk, the neutral pass and the
peak form a Crossing, excluded for a live operator with a uniform
ending by `noCross`.

For a terminal choice a neutral walk into V would precede the
peak. Thus the walk loses exactly one and its prefix is maximal.
The wall test on the pushed R(t) folds the whole term to R(V)
on the input list of that walk. We have transported both the
source and R(x) ≥ R(V). The source cost, walk cost and k still
sum to less than N.

## 2. What a maximal pass leaves after one application

[Pivot](../../formal/FrontierResearch/SingleLinked1215Pivot.lean) · [Applied](../../formal/FrontierResearch/SingleLinked1215Applied.lean)
· [Quiet](../../formal/FrontierResearch/SingleLinked1215Quiet.lean).

Call p eligible here when it is guarded or live (`Pays`). For
a maximal pass by an eligible U a b on the inner occurrence, a
is eligible. The receiver must be maximal before the peak from
a applied to the operand. This makes b dead. Thus liveness can
come only from a. For a guard use the original argument that a
strictly losing b cannot be maximal. This extends the earlier
maximal walk and pivot arguments.

Say p has an applied peak on w,E if p w has a peak on E with
activation. Suppose a peak from p on z,E reaches y on S, then
another peak from y on S reaches x, with activation. If y has
an applied peak on S, then p z has an applied peak on E. Charge
the first peak and the applied peak for this conclusion. Require
that both the ordinary two-peak sum and this charged sum are
within the budget.

Prove this by induction on the first peak. A step lifts and K drops
its argument. At unary U the output is w,D where E=w,E′.
The actual receiver is maximal on y w. Join its peak with the
assumed peak from y w and undo the U step. In the two-slot
case first apply induction to the peak at the first slot.
Join that same peak to the second ordinary one. Apply induction
again to the maximal receiver's peak with this join as the next
ordinary peak. Undo the U step. A last neutral lift is impossible
since it would precede the second ordinary peak. This proves
`appliedJoin` without assuming an unchanged list.

Suppose now p passes u maximally from w,E to S in i steps and
u activates on S. Assume eligibility of p, i ≤ N and that p u
has no applied peak of cost at most i on w,E. Then u admits two
zeros of combined cost less than i, ending on S. Moreover R(u)
admits no peak with activation at the input of these zeros of
cost at most their sum. To prove it strip steps and use the
preceding paragraph in the inner case to carry any contrary
applied peak back to the root. Bare K and U are ineligible.
At the terminal the prefix passes R(u) maximally, then a
neutral walk enters u. A peak from R(u) at this point, within
the cost of the walk, would join to the prefix peak with w
applied. Thus the first pass in the walk cannot be maximal.
A loss first would need a maximal self pass, impossible by
`noSame`. This proves both assertions of `zerosUnder`.

Apply this with a source at U y t z on E and a maximal pass
by t on y z from R(z),E. Fire the U step. The source excludes
the applied peak. To work with Y=U x z prepare y to U x **first**.
Use `downstream` on the source to obtain a walk with a prepared
output list. Prepare the pass and its activation on that list.
Prepare the walk with the new subject t Y R(z), then prepare
the pass and activation again on the resulting list. The new
costs do not increase. The walk now excludes an applied peak
there by the encounter condition. Apply `zerosUnder` at Y.
This is the reason no assertion that the original list works
for the new pair is needed.

For live x, such a pair at Y excludes eligibility of z. Use the
[ordinary pivot proof](regular.md) at cutoff N−1. The self pass
forces the pivot, hence a uniform ending of x and a peak on
Q(Y) at the input of the self pass, costing at most that pass.
In the first zero, a terminal with neutral walk would meet
this peak. A terminal losing one would give a maximal prefix
and hence a peak on R(Y), just excluded. An inner first slot
must be neutral since it is live before the peak. The eligible
receiver then supplies a walk into x Q(Y), giving the forbidden
Crossing. The earlier pivot arguments need only the smaller
shield here, since the pair costs strictly less than the
maximum by t and that maximum itself costs less than N.

## 3. The two right copies

[Choice](../../formal/FrontierResearch/SingleLinked1215Choice.lean).

Put P=V, so P reduces to U y t. If a neutral pass by P on z
is activated, it must use the terminal. Its inner route would
use the strictly losing y. Thus either P z has a peak on the
input of the pass, from a maximal terminal prefix, or a shorter
neutral walk into z ends at the output of the pass.

We will also use a loss-one test. Suppose P passes z losing one
with a source at P z, followed by a peak at z and activation.
Assume P z > R(z) is false. A terminal with nonnegative prefix
would give that strict comparison. A negative prefix gives a
neutral walk before the peak at z. On the inner route y loses one,
so t passes y z maximally. Section 2 says z is ineligible,
whereas its peak gives a guard. This proves `neverLoss`. Likewise
if P has a peak on z,E with a source at P z on E, stripping
that peak to U y t exposes the same maximum by t. Hence z is
ineligible by `neverPush`.

In the loss-one walk from R(P), entering Q(P) maximally would
already give a peak on R(P) at the source. If the exit from
Q(P) is by a push, the entry is neutral. It gives a neutral
walk on Q(P) by the first paragraph. Apply `neverPush` with z=P,
which has a peak. This excludes the middle P.

For the last P the self pass cannot be maximal. Hence the two
gains are zero and minus one in some order.

- With neutral entry there is again a walk on Q(P). The entry
  gives R(P) ≥ Q(P), with R(P) live. Apply the loss-one test
  with z=P.
- With neutral exit a walk into P would meet its peak. Hence
  Q(P) has a peak on the output of the first pass. Apply the
  loss-one test with z=Q(P). Indeed R(P)>R(Q(P)) would give
  R(P) ≥ Q(P). The activated neutral self pass would then
  require an unguarded P, contradicting its peak.

All the sources and peaks used in these tests stay within the
original bound on the source, walk and final peak. This leaves
only the zero-cost push from R(P), so z=Q(P) is ineligible.

## 4. The clock for the surviving receiver

[External](../../formal/FrontierResearch/SingleLinked1215External.lean)
· [Shorten](../../formal/FrontierResearch/SingleLinked1215Shorten.lean)
· [Dead](../../formal/FrontierResearch/SingleLinked1215Dead.lean).

Since z is dead, R(z) is dead too. R(x) ≥ R(P), and R(P)
reduces to t (y z) R(z) with at least one step. Any activation
there must come from t (y z). The guarded maximum gives
t (y z) > R(y z). Preparing y to U x gives R(x)>R(Y).

If z a reduced to K a for every a, the opposite comparison
would hold. Here is the operational proof. In the external list
of an activation of R(Y), change every name to F. The activation
survives at the same cost. Passes only observe applications and
the two primitives up to the selected copy. Induction on pass
cost preserves the selected position and permits corresponding
changes in its output list. Induction on the activation then
keeps the selected source unchanged.

Pack this list as arguments of R(Y). Shorten the three Y's
to x. Under application each head step upstairs either has a
matching step below, or exposes Y a at the head. In the latter
case finish the head path upstairs through z (x a) R(a) to
x a. No step below was needed. Induction on the original cost
therefore gives an activation at no greater cost from the
shortened packed term. Bare X is unchanged. Unpacking preserves
the origin because the external list now contains no X.
This proves R(Y) ≥ R(x), impossible by liveness of R(x).
The argument uses no η rule.

## 5. Induction and limit

The formal implication `shielding` is by induction on N. The zero
case is empty. At a failure of the shield the preceding argument
gives the specified fast U ending. Use the induction hypothesis
at N−1 in section 2, with the no-event and no-encounter hypotheses
restricted to that cutoff. Sections 1–4 now imply `Remaining`.
Thus exclusion of `Remaining` would prove the shield, exclude
both ordinary alternatives and rule out the linked event and
then closed β completeness without η. This last exclusion is
conditional. The inner case and the dead receiver case still
need to be decided.
