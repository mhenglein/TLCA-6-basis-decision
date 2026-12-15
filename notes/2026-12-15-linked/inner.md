# Excluding the inner occurrence in the two-case reduction

15 December 2026 · [previous alternatives](variable.md) · [proof plan](inner-route.md)
· [formal conclusion](../../formal/FrontierResearch/SingleLinked1215TwoInputs.lean).

**Result.** The inner alternative of the previous reduction cannot
occur. Hence a positive linked event requires the first V in
R(V) = V (V V), with a dead, unguarded square Q(V) which does
not act uniformly as K. The remaining test is `SoleTest`.

Here is the idea. The inner route forces two neutral passes at
x V. The second, with the clock from the first, makes x V
unguarded. But x passes both itself and V neutrally and there is
a peak on V. With the smaller shield, the clock and the unary first slot
of V, we prove that these two passes force a guard on x V.
The peak by itself would give no information on how x acts on V.

Use the conventions of the [linked problem](README.md).
A guard is the inductive [Guard predicate](../../formal/FrontierResearch/SingleRightFilter.lean).
It holds for K a, U a, names and U a b with a guarded or b
strictly losing on every pass. It propagates backwards through
head steps. A peak from p to q is the [gain-one certificate](../../formal/FrontierResearch/SingleLinked1215Peak.lean)
on the specified lists. A tier is a peak with an activated target,
with a given upper bound on the peak cost. Each pass, walk or
peak below ends with an activation from the indicated term.
All sums omit the final activation cost.

## 1. Applying a peak

[ApplyGuard](../../formal/FrontierResearch/SingleLinked1215ApplyGuard.lean). Assume there is
no earlier event or encounter below a cutoff n. An encounter
would be a neutral walk into a peak on its precise output list.

**Lemma.** Given a peak from p on z,E to a guarded y on S,
of cost at most n, p z is guarded.

Induct on cost. A head step transports the result. K drops z
and U has y in the first slot after the application. For a
pair U a b, first use induction on the peak from a on z,D
to y. This guards a z. The receiver b is maximal on a z
with R(z) first on the list. Its peak has smaller cost.
Apply induction to it, using the guard just obtained.
One U step finishes the case. At a lift, a peak to R(y)
precedes a neutral walk to y. Since y is guarded, the
[shift](../../formal/FrontierResearch/SingleLinked1215Gate.lean) gives a peak from R(y)
on that very input within the cost of the walk. Joining
the two peaks uses z and guards p z.

## 2. A loss of one on a unary first slot

[LossGuard](../../formal/FrontierResearch/SingleLinked1215LossGuard.lean). Assume the shield
holds at n. Let P reduce by head steps to U y w, with y
reducing to K B or U B. Suppose a walk from R(P) to P loses
one, then a peak leads from P to B, followed by a tier at B.
Let the sum be strictly below n. **Then R(P) is guarded.**
There is no condition on w.

A neutral pass by P must use the terminal triple, since y can
only lose. It either has a maximal terminal prefix, giving a tier
at the application, or a shorter neutral walk on the operand.
A terminal loss of one immediately before a tier forces a strict
delay of the application relative to the operand's triple. A
negative prefix would instead leave a neutral walk into that tier.

* A push of Q(P) gives the result by section 1, since B has
  a tier. A maximal pass by P on Q(P) guards R(P) directly.
* At the middle copy the entry to Q(P) is neutral. A neutral
  walk on Q(P) is impossible, since the peak to B and its
  following tier join with P applied to give a tier on Q(P).
  This leaves a maximal terminal prefix.
* At the last copy a maximal self pass is impossible by
  `noSame`. The two remaining orders have gains (−1,0)
  and (0,−1).

In the first order the neutral self pass forces a tier on Q(P).
A terminal loss on Q(P) would force R(P) > R(Q(P)), hence
R(P) ≥ Q(P). As usual the comparisons allow a change of list.
This would make the neutral self pass avoid every guard, although
P has a peak. Thus the loss is inner. Necessarily y reduces to
U B and w is maximal on y Q(P). This operand is guarded
because B is guarded. Apply section 1 with R(Q(P)) first
on the list and undo the head steps.

In the second order we may assume a neutral walk enters Q(P),
since the other possibility already gives a tier on R(P).
The entry gives R(P) ≥ Q(P), so the self loss cannot be
terminal before the peak. Again y reduces to U B. The receiver
w passes y P maximally on the blocked R(P), with a source at
w (y P) R(P) from the walk on Q(P). The positive head path
from the live Q(P) makes the application clear. The
[blocked maximum test](../../formal/FrontierResearch/SingleLinked1215Change.lean) applies.
If w acts as K on all inputs then R(P) reduces to U B Q(P)
and is guarded. Otherwise there is a last neutral lift into
y P up to head steps. The walk into Q(P), the fold to y P
and this last lift give consecutive neutral walks after
preparing y P to U B P, by [fromLast](../../formal/FrontierResearch/SingleLinked1215UniformEnd.lean).
The fold costs at most the self pass. The two walks force
two zeros and a preceding walk at U B P. The
[ordinary exclusion](../../formal/FrontierResearch/SingleLinked1215Regular.lean) rules this
out since B is live and P guarded. This proves the lemma.

## 3. One operand beyond a band

[BandEnd](../../formal/FrontierResearch/SingleLinked1215BandEnd.lean) and [Wide](../../formal/FrontierResearch/SingleLinked1215Wide.lean).
Call B slotted if it reduces to a U pair whose first slot
reduces to K a or U a. Suppose a neutral pass by p on v
begins on L,w,E and ends at a [band](../../formal/FrontierResearch/SingleLinked1215Prefix.lean)
with recorded list L, going from v to B. A band consists
of a unary peak on B and successively modeled unary peaks,
one more for each recorded triple. The bottom B is slotted
and has a further tier. Count the pass, band and tier strictly
below n. Then **p v with L and w applied is guarded**.

First transport a guard across a maximal prefix on its actual
lists (`widePrefix`). A pending calculation is such a neutral
pass and band, allowing recorded operands to be applied and
maximal prefixes to be attached. Across a peak with first
operand z and remaining list L,w,E, preceding a pending
calculation with recorded L, the output begins L,w′ for some
w′. A guard after applying L,w′ there gives one after applying
z,L,w here. Induct on peak cost. K and head steps preserve
the suffix. At U with L empty, use section 1 on the actual
maximal receiver. Otherwise move the first recorded operand
into the pending term and recurse on that receiver. In a pair
recurse first on the receiver with the first-slot peak
attached to the pending calculation, then on that first-slot
peak with the output just found. A lift would put a neutral
walk before a pending calculation with a further tier, excluded
by [noExtended](../../formal/FrontierResearch/SingleLinked1215Corner.lean).

Now induct on the sum of neutral pass and band costs. Head
steps are immediate. For the inner route one of the two passes
is maximal. If the receiver is maximal, transport the inductive
guard as just proved. If the first slot is maximal, it acts
as K or U by [bandCanon](../../formal/FrontierResearch/SingleLinked1215Neutral.lean). Add
its peak to the band, record R(v) at the front and recurse
on the shorter sum. A neutral terminal route to the unary v
must use the push of Q(v), by [tripleLeft](../../formal/FrontierResearch/SingleLinked1215Band.lean)
and the exclusion of neutral walks to a unary head. Its
prefix is maximal. For an empty L, section 1 guards R(v)
via the bottom peak and then applies to the prefix. For
nonempty L, join through the band with L applied using
`offLeft`. This gives a peak to B on w,E. Use section 1.

It remains to check bare U. With no recorded operand U v w
is guarded by the peak on v. With one recorded operand R(y),
let v reduce to K y or U y, and y to K B or U B.
The U step gives R(y) (v w) R(w). In the K model the
remaining band on v w shortens the induction, now with
R(w) applied. In the U model set P=v w. There is a peak
from P to B by joining the first two peaks. The neutral
pass by R(y) on P must be terminal. Indeed R(y) reduces
either to B, which is slotted, or to U B Q(y). In the latter
case an inner choice would require B neutral before the
peak on P, since B is live and cannot be maximal there.
This gives a tier on B P, since a neutral walk on P would
meet its peak. But the maximal guarded Q(y) would supply
a neutral walk on B P. Thus in either case the terminal
prefix is maximal, followed by a loss-one walk to P.
Section 2 guards R(P), so section 1 guards the result
with R(w) applied.

With two or more recorded triples the top U model is excluded
by [noModelU](../../formal/FrontierResearch/SingleLinked1215Bare.lean). In the K model
remove the first layer and use the terminal argument,
as [stackedEnd](../../formal/FrontierResearch/SingleLinked1215Band.lean) forces the
receiver to be terminal. The next recorded operand has
become its triple. The terminal proof uses only the tail
of the recorded list, as expressed by `SameTail`.

## 4. Two inputs to the same operator

[TwoInputs](../../formal/FrontierResearch/SingleLinked1215TwoInputs.lean). Call p ready on
x if p passes x without loss in at most n steps, R(x) is live,
R(x) ≥ p x and each positive head reduct of p x avoids
the grade-zero fence of x. These conditions pass to each
first slot. A terminal choice would give a strict delay in
the wrong direction. The inner choice uses the receiver
comparison and [noInnerWall](../../formal/FrontierResearch/SingleLinked1215Fence.lean).

If p is ready on x and passes V maximally before a peak on V
with sum below n, p acts as K or U on all inputs and admits
the same lists at that primitive. Induct on the maximal
pass. A terminal choice would put a neutral walk before
the peak. On the inner choice the first slot has the claimed
model by induction. The receiver has the same two possible
models by [uniform](../../formal/FrontierResearch/SingleLinked1215Uniform.lean), since
the triple of a unary head on live V cannot be plain.
The receiver cannot act as U, since that would expose the
blocked R(x) at the head of the self calculation. With K
it drops precisely the first operand. This argument uses
the fence on x without imposing any fence on V.

Finally, if the second pass is neutral instead, and V is
slotted, then p V is guarded. Induct on that pass. Bare U
and steps are immediate. The terminal prefix must be maximal
as its walk cannot be neutral before a peak. For an inner
choice with maximal receiver use the induction hypothesis
at the first slot, then section 1. With maximal first slot
use its model just proved, and apply section 3 with a
one-peak band, extra operand R(V) and bottom V.

Apply this to the [inner alternative](variable.md) with p=x
and n=N−1. The neutral self pass costs at most n and makes
x ready. The second sum is strictly below n because even the first
of the two omitted zero passes costs at least one contraction
(`stepsCost`). Thus the smaller shield suffices. We have proved
that x V is guarded. But the clock from its first zero, the
actual second zero and its activation give a self spine with
at most one loss. This forbids the guard on that very x V. This is `noDeep`.

The other branch is open. `bySole`, `fullBySole` and
`closedBySole` are conditional. In particular, `allLinked`
shows that excluding all Earn events would exclude every
positive total gain with the shared list and final activation.
The two single-pass bounds then supply all the necessary
clock, spine and individual gain conditions. The implication
to closed β completeness is used only in the direction
from completeness to a necessary event, without η.
