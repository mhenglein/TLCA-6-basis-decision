# The neutral receiver and the one remaining exceptional form

15 December 2026 · [C085](../../research/claims/C085.md) · [statement and controls](README.md)
· [maximal receiver test](cancel.md) · [formal reduction](../../formal/FrontierResearch/SingleLinked1215Corner.lean).

This checkpoint gives the original three alternatives at
[f463547](https://github.com/mhenglein/TLCA-6-basis-decision/commit/f4635473ec06be777d310f83c743993db3714ec2).
For the subsequent weakening of the contact hypothesis and the
corresponding changes to the Lean statements, see
[the comparison at a lift](constant.md). In particular, the
revised Meeting explicitly requires a shortest walk to its output
and excludes cheaper contacts that carry an extra peak.

Let K x y → x and U a b z → b (a z) (z (z z)). Put Q(t)=t t,
R(t)=t Q(t) and A(t)=R(U t). We use the original untyped,
origin-sensitive passes and grouped costs. Activation must reach
the inert name X from the indicated term, on the empty final list.

**Result.** If a positive linked pair exists, one of the following
three configurations must occur. Here N denotes the cost of the
indicated configuration, before the final activation. We require
that no cheaper positive event, ordinary encounter or contact
exists. For Junction and Flat the last exclusion is supplied
separately by the descent in section 5. For a Meeting it is part
of the definition. A contact is defined in section 1.

1. An ordinary Junction with the [two zeros and pivot](cancel.md)
   at U d t, where t is guarded and d is a live, unguarded end of
   its first slots.
2. A Flat event at t with the same two zeros and pivot at A(t).
   This now covers every possible neutral receiver in Flat under
   the stated exclusions. No terminal choice by that receiver is
   assumed.
3. A contact with an exceptional activation. The triple on t must
   enter Q(t) maximally, then choose its **left** t. The chain of
   maximal receivers in that activation ends at

       U v R(y),       v →* U y,       y →* K x or U x.

   In particular v →* K y is excluded. With t supplied to this
   last node, R(y) passes v t neutrally from R(t),E to z,D. The
   continuation includes a maximal passage by t on y z with R(z)
   pushed before D. The actual passage through v can take more
   steps than the primitive model. Both use the same endpoint
   lists. In `Corner`, j counts the exceptional pending calculation
   alone. The maximal passage by t and the subsequent peak on y
   together cost strictly less than j. See section 4.

These are necessary cases. The subsequent [ordinary exclusion](regular.md)
settles the first two under the stated minimality assumptions. An example of one alone would not imply positive gain.
[ThreeTests](../../formal/FrontierResearch/SingleLinked1215Corner.lean) states the missing exclusions.
The implication to closed β without η uses [C085's filter](../../formal/FrontierResearch/SingleRightFilter.lean).

## 1. One neutral passage with several maxima

We use the [maximal certificates](comparison.md) called peaks.
A peak from p to y transfers activation with gain one. A peak from p
to y followed by one from y to x can be joined at the first operand z,
giving a peak from p z to x with that operand removed from the input.
The two costs add. We use these facts when the total is at most N
and there is no event or ordinary encounter below N. A fold uses head
steps and neutral walks from R(u) to u, joined at identical lists.
A wall is a blocked expression relative to a term, as in the
[loop argument](second.md). A fence of grade zero is the stronger
[blockage test](comparison.md). A blocked term need not be dead.

A **band** consists of at least one consecutive peak. The last,
from v to t, requires v →* K t or U t. At each extra layer, with
peak from v to y, require v →* f y for f equal to K or U, with a
pass by f on y between the same lists at no greater cost. At this
layer prepend R(y) to the list L of recorded arguments. Thus L is
empty at the bottom and has length one less than the number of
peaks. The activation at t is always retained. The recorded list
is separate from the actual lists of all the passages.

Define a pending calculation with recorded list L by these three
rules. All costs except the final activation are counted.

- Pass neutrally through an operator on v, then use a band from v
  with recorded list L.
- For a calculation on p with recorded list z,L and input z,E,
  use p z on E with recorded list L. The cost is unchanged.
- Precede such a calculation on y by a peak from p to y with input
  z,E. Use p z on E and keep the recorded list of y. Sum the costs.

A **contact** is a neutral walk from R(p) to p followed by a
pending calculation on that exact output. We do not require the
recorded list to be present on this output. A pending calculation
can always shorten the recorded list to any prefix at no extra
cost. In the first rule truncate the band and put the remaining
activation in the uncharged suffix. In the second rule retain the
extra z before the shortened prefix. The third is immediate.

Here is the extension of [cancellation](cancel.md). Suppose a peak
from p to y starts with z,L,w,E, followed by a pending calculation on
y with recorded list L. Suppose w is a wall, the term p z applied
to L and w is clear of the wall, and no contact costs less than N.
Use the bounds above, now including the pending cost. Then the
peak ends on **L,w,D** for some D. The term p z applied to L and w
folds to y applied to L and w, from E to D at the peak cost.

Induct on that cost. A step and K are immediate. At unary U with
L empty use the original wall test on the maximal passage through
z, with R(w) pushed. If L starts with x, the defining U passage
through z is maximal on y x with R(x) pushed before the tail of L.
Use the second pending rule at y. Induction retains the tail and
the U step retains x. For a binary U c b, the first-slot peak from
c to y with z pushed gives a pending calculation on c z by the
third rule. Apply induction first to the receiver peak, then to
the first-slot peak. The two folds compose. A last neutral lift
would give a contact of cost strictly below N, since we remove
its positive peak prefix. This proves
[cancelPrefix](../../formal/FrontierResearch/SingleLinked1215Prefix.lean).

## 2. Where the neutral receiver can lead

Consider a neutral pass through p on v starting with L,w,E followed
by a band on v whose recorded list is L, ending at t on D with
activation. Require w to be a wall relative to t. Suppose p v
applied to L and w has no grade-zero fence, and the sum of the
neutral and band costs is less than N. Keep all three exclusions.

**Lemma.** This entire application folds to t on D at the stated
sum of costs, or folds to R(u) with u →* K t or U t. In the latter
case the remaining cost plus the original final activation cost
activates R(u) on the output of the fold.

Induct on the sum. A head step is immediate. For a binary U on
the inner route write c for its first slot and b for its receiver.
Their gains sum to one, so one gains one and the other is neutral.

If c is neutral, the passage through b is maximal on c v with
R(v) pushed. Cancel its peak by section 1. Recurse on c v with
the very same L and w. The fence condition descends because a
grade-zero fence propagates backwards through a fold. If c is
maximal, its input v already has a peak. Also R(v) cannot be
plain, by the unary head of v and liveness of its payload.
[Uniformity](balance.md) supplies a primitive model for c v.
Prepend this layer and R(v) to the band, and recurse on b.
The initial U step supplies the strict decrease in both cases.

At a terminal choice the prefix must gain one on R(v) and the
walk through the triple must lose one. Indeed a neutral walk on
a unary head is impossible. A walk losing one must use the left v.
A unary K cannot pass. Every pass by a unary U loses one, and
entering either copy in the square costs another operand. With
a single band layer the wall test on the maximal prefix therefore
gives the second conclusion. With at least two layers join the
first two peaks with Q(v) pushed, giving a peak on R(v). Join
the terminal prefix to this peak with the first recorded argument
pushed. Join the remaining peaks on the remaining arguments in
order. The wall test gives the first conclusion. This argument
also permits replacing the first recorded argument by another
specified term throughout the incoming passage. See
[tripleLeft, offLeft and terminalBand](../../formal/FrontierResearch/SingleLinked1215Band.lean).

It remains to check bare U. A single layer gives U v w, already a
wall. With more layers write y for the next term of the band.
The list starts R(y),z, where z is w for two layers, and R(x)
with x the term after y otherwise. The U step gives a neutral
pass by R(y) on v z, with R(z) pushed. The first peak from v to y
starts with z. Its primitive model is one of K and U.

- For two layers, the U model makes v w a wall. Its passage through
  R(y) would give grade one before applying R(w), hence grade zero
  afterwards, impossible. The K model drops just w. Now v w →* y.
  Join the two peaks using w. Recurse on R(y) with the new unary
  input v w and blocked R(w).
- With at least three layers, the U model requires R(x) to pass
  y applied to the next operand maximally, followed by a peak
  obtained by joining two further peaks. Thus R(x) is plain by
  [plainOnPeak](../../formal/FrontierResearch/SingleLinked1215Uniform.lean), impossible at a
  unary head on a live argument. For K, v z →* y and the same
  joining operation shortens the band. If y →* K x then R(y)
  reaches x, itself unary, and cannot pass neutrally. If y →* U x
  then R(y) reaches U x Q(y). Its first slot x strictly loses
  whenever it passes. An inner neutral passage is impossible, so
  use the terminal argument above with R(z) replacing z.

This proves the [bare cases](../../formal/FrontierResearch/SingleLinked1215Bare.lean) and
[neutralBand](../../formal/FrontierResearch/SingleLinked1215Neutral.lean).

In Flat, apply this lemma at the [actual neutral receiver](balance.md)
with one layer. Its input has the unary head and its last maximum
gives the required peak. A positive step of the live square cannot
lead to grade zero. The prior fold from Q(t) preserves this exclusion
at the receiver. More precisely a fold from Q(t) either still ends
at Q(t) or ends outside grade zero. A lift cannot start with R(x)
equal to Q(t). The application ending with R(t) differs from Q(t)
by size. Compose the folds. A fold to t, or to R(u) with u →* K t,
contradicts [noFoldReturn](../../formal/FrontierResearch/SingleLinked1215Prepare.lean). The remaining
case has u →* U t. The lane exclusion rules out a head path, so
the last-lift argument gives the two zeros at A(t) and the
[pivot](../../formal/FrontierResearch/SingleLinked1215Pivot.lean). This proves `turnFlat`.

## 3. The first contact

A shorter contact is a real alternative in section 2. To identify
its shape, first shorten the recorded list to empty. We may take
a contact of minimum cost before the first event. If an ordinary
encounter comes sooner, use that encounter instead.

We use a certificate called a pulse. A regular pulse has a peak at
no greater cost followed by activation. Two further starting
forms are permitted, each with its actual neutral passage through
U followed by the band and activation.

- U v, for a band on v with no additional layers.
- U v R(y), for a band on v with exactly one additional layer
  over y. The operand R(y) has already been applied.

Close these certificates under head predecessors and under the
following binary U rule. In U c b acting on z, the receiver b
passes c z maximally with R(z) pushed. Then c has a pulse with z
pushed before the receiver output. Count both costs and the U
step. Every pulse gives activation and is guarded through the first
slots. In the second starting form this uses the unary head of v.

**Claim.** A pending calculation on p whose input begins with
its recorded list L gives a pulse on p applied to L, on the rest
of that input, at the original cost. Here the pending cost can
equal N. The three exclusions are strict below N.

For the prepaid rule of a pending calculation repeat the cancellation
proof without w. Preserve L exactly. Instead of a fold, show that
a pulse on y applied to L supplies a pulse on p z applied to L,
increasing the cost by the peak cost. The sole change at the
bottom of that induction is a unary U with L empty. Its maximal
receiver and the pulse on y give the binary U rule of a pulse.
The last lift is still excluded by the pending continuation.
This is [paidPrefix](../../formal/FrontierResearch/SingleLinked1215Pulse.lean).

For the neutral rule use the induction from section 2 without w.
A terminal at one layer already has a peak into the triple followed
by activation. At more layers use the joined peak. Bare U with one
or two layers gives precisely the two additional forms above. For
three or more layers the previous proof still gives a terminal or a
contradiction. In the inner case with c neutral, use the prepaid
rule just proved. With c maximal add a layer as before. Finally,
applying a recorded argument merely changes where the list begins.
This proves [pulsePending](../../formal/FrontierResearch/SingleLinked1215Exposure.lean).

If the pulse is regular, the incoming walk and that peak give an
ordinary encounter, no later than this contact. This continues to
hold when there are binary rules and head predecessors above a
regular pulse. The same rules construct an ordinary peak. Otherwise
follow just those rules to a nonregular starting form. A path of
head steps and maximal receivers to such a form is a
[journey](../../formal/FrontierResearch/SingleLinked1215Journey.lean).

## 4. The exceptional exit

Write t for the term of the first exceptional contact. Its guard
forces the [shift](../../formal/FrontierResearch/SingleLinked1215Gate.lean). Thus t passes Q(t)
maximally. From the square there is either a push of t itself or a
self passage losing one. A cheaper neutral walk on Q(t) ends at
the output of the first passage.

**The loss is impossible.** Follow the first slots of t all the
way to the last unary K or U. At a binary U the self passage losing
one must pass through the receiver maximally and again lose one
in the first slot. The [Side proof](comparison.md) applies as
follows. At a terminal a nonnegative prefix contradicts the
transmitted activation comparison, while a negative prefix requires
a cheaper neutral walk on t. Such a walk followed by the original
pending calculation is an earlier contact. In the inner case a
maximal first slot, being guarded, would likewise require a cheaper
walk on t. A neutral one contradicts its guard and the comparison.
This leaves only the stated split.

Unary K cannot pass. At a last unary U d, d must itself be guarded
by the two exceptional forms. Apply the [maximal receiver test](cancel.md)
along the journey. If all receivers act as K the maximal passage
on Q(t) descends to U d, which strictly loses. Otherwise the last
lift, combined with the cheaper walk on Q(t), gives two zeros at
U d t. This forces d unguarded. The sum used here is strictly
below N. The cheaper walk costs less than the entry passage, and
the journey leaves at least the final pending cost or a last
contraction. This proves [onlyPush](../../formal/FrontierResearch/SingleLinked1215Exit.lean).

On pushing t, follow the exceptional pulse through its maximal
receivers. A final bare U v fails by the same last-unary argument.
Thus the endpoint must be U v R(y), and now the question is
whether v reaches K y or U y.

**Erasure.** For a pulse supplied with a wall w, if the application
escapes grade zero, the operator erases any next input under the
[allowed changes](../../formal/FrontierResearch/SingleLinked1215Erase.lean). Induct on pulse
cost. The regular case is the earlier erasure lemma. A head step
can be matched unless the head was already blocked. The binary rule
uses the fold through the maximal receiver to descend to the first
slot. Its erasure excludes any inner passage in the changed term.
The receiver peak with R(w) pushed excludes any terminal there,
since w can be changed arbitrarily. A bare U v would be blocked.
In the extra form U v R(y) apply the two-layer calculation in
section 2 with w. It excludes the U model for v and leaves
v w →* y. The peak at v gives erasure there. At R(y) on v w
use the joined peak and section 3 for the shorter pulse. Induction
on this pulse with R(w) blocked excludes the terminal in the change.
The proof allows the target of the joined peak to differ from the
term defining the wall. See [erasePulse](../../formal/FrontierResearch/SingleLinked1215Opaque.lean).

If the primitive model for v is K, v t →* y. Along the journey,
the maximal passage on Q(t) cannot choose a terminal above this last
node. Indeed applications to t and Q(t) at every lower first slot
are related by the allowed changes, since K y discards its input and
R(t) is a wall. The maximal receiver on the t side erases under
such changes. Hence the passage descends to U v R(y). There an
inner passage is impossible since v reaches K y. For a terminal,
apply the new erasure test to R(y) on v t with R(t) pushed.
The underlying pulse is supplied by the neutral receiver and the
peak on v t obtained by joining the two band peaks on t. This
excludes even a passage on R(Q(t)) after the change. The U model
is therefore necessary.

Finally the primitive U model acts on y with t at the front. Its
next operand z and the defining U passage give the maximal passage
by t on y z, retaining z for the following peak on y. These are
[lastContact and cornerTest](../../formal/FrontierResearch/SingleLinked1215Corner.lean).

## 5. Budget and unresolved cases

The proof can be read without selecting a global minimum. Assume
the three stated cases impossible. By strong induction, whenever
no event costs less than N, neither an encounter nor a contact
costs less than N. For each putative earlier witness apply
induction at its own cost. For a contact first discard unused
layers as in section 1. An ordinary peak of strictly lower cost
would violate induction. At equality use the ordinary Junction.
An exceptional pulse gives case 3. The earlier [Flat or Junction
argument](comparison.md) now leaves only Flat with no cheaper
contact. Section 2 gives case 2. Thus all events are excluded
under those three hypotheses.

Neither the activated pair of zeros nor the extra maximal test
at the last node constitutes the original positive pair. No
assertion of closed completeness, or unconditional exclusion for
the fourth body, is made. The plans record [the neutral test](prefix-route.md),
[the first contact](contact-route.md) and [the exit test](last-contact-route.md).
