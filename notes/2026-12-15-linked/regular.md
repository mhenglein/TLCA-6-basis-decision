# Exclusion of both ordinary cases

15 December 2026 · [C085](../../research/claims/C085.md) · [the three alternatives](contact.md)
· [formal conclusion](../../formal/FrontierResearch/SingleLinked1215Regular.lean).

This is the argument at
[6d7401f](https://github.com/mhenglein/TLCA-6-basis-decision/commit/6d7401fcdff2699f0dd96ad767b9fa2df9d48a25).
The current proof [weakens the third hypothesis](constant.md).
The old hypothesis implies the new one by `quietShield`.

For K x y → x and U a b z → b (a z) (z (z z)), write
Q(x)=x x, R(x)=x Q(x) and A(x)=R(U x). A pass stops on a
selected copy of its argument before inspecting it. We count grouped
head contractions. Gain is the decrease in the length of the operand
list. Every route below continues to bare X from the indicated
source. The [linked question](README.md) asks for two passes by the same
t on Q(t) and then t, with positive total gain and that activation.

**Result.** A positive linked pair requires the exceptional contact
of [section 4](contact.md). Under the three minimality conditions the
ordinary Junction and Flat alternatives are both impossible. A central
point is that a neutral passage by a live operator can transmit two
successive maximal certificates. We need a unary head for the
first of those certificates only. The second can be on a square.

More precisely, fix N and suppose no positive event, ordinary encounter
or contact costs **less** than N. The definitions are those of
[the comparison](comparison.md) and [the three alternatives](contact.md).
In particular, the last activation after the indicated passes is free.
Each later use of its prefix as a certificate includes that prefix's
cost in the stated budget. A peak is a certificate of gain one, witnessed
on particular lists. A neutral walk is a walk from R(y) to y at equal
list lengths. It is not a general equation R(y)=y.

**Pivot exclusion.** Let x=U a b with a live and b guarded. There
cannot be a neutral walk into R(x) followed on its output by a
neutral pass through x on Q(x) and a neutral pass through x on x,
with activation at that x, if the three costs sum to less than N.
Thus [Turning](../../formal/FrontierResearch/SingleLinked1215Pivot.lean) is impossible with live
first slot under these conditions. This is the form needed in both
ordinary cases.

## 1. Landing from a neutral self pass

[Pivot](../../formal/FrontierResearch/SingleLinked1215Pivot.lean) · [Recur](../../formal/FrontierResearch/SingleLinked1215Recur.lean).

First suppose only that the self pass of x on x costs k<N, that
R(x) is live and that R(x) ≥ Q(x). Here ≥ and > compare the cost
of obtaining an activation on some list, in the precise sense of
[section 1](comparison.md). These assumptions follow from the two
neutral passes. In particular we do not yet use the incoming walk.
The proof of [the pivot](cancel.md) gives the following data,
also recorded in `pivotSelf`. Put y=a x.

- The receiver b passes y maximally from R(x),S to L in h steps.
  Then a passes x neutrally from L to D in n steps, with
  h+n+1=k. The activation is on D.
- Q(x) folds to R(y) from S, then a neutral walk enters y,
  ending on L. Their costs sum to h+1. The walk costs less
  than h. A fold is a sequence of head steps and neutral walks
  on matching lists.
- Q(x)>R(y) and R(x)>y. There is no preparation of y to x.
  A preparation can reduce separate subterms by head steps.

The term y has no grade-zero fence relative to x. Otherwise R(y)
has one too, and propagation backwards along the fold contradicts
the escape of the live square Q(x) after its first step. More
formally the fold preserves the alternative of being Q(x) itself
or being clear. R(y) differs from Q(x) by size.

Apply the [neutral receiver argument](balance.md) to the neutral
pass from y, with its preceding walk. The alternative of folding
to U x is impossible. The preceding walk would transport to a
neutral walk on that unary head. Thus there is a neutral receiver
after a chain of maximal ones. By [the general landing lemma](contact.md)
the computation folds either to x or to R(v) with v reducing to
K x or U x. In the latter case we retain the activation at R(v),
charging at most n steps for the fold.

A fold back to x, including one via R(v) with v reducing to K x,
is impossible. With only head steps it prepares y to x. With a
last neutral walk the prefix goes to R(p) with p reducing to x,
so y ≥ R(p) ≥ R(x), contrary to R(x)>y and liveness.
Consequently the only landing is at R(v) with v reducing to U x.

We use two forms of transport. If a neutral walk into y precedes
a fold from y to R(v), split the fold at its last neutral walk.
If one exists, transport the incoming walk down the preceding
fold. Prepare both walks along the remaining head path and
v →* U x. This gives two consecutive walks into R(A(x)) and
A(x). Their costs sum to at most the original incoming walk and
fold costs. The inner walk has two zero passes by
[`twoWalks`](../../formal/FrontierResearch/SingleLinked1215Prepare.lean). Alternatively, if two
consecutive walks into R(y) and y were already available and the
fold is a head path, prepare both directly to A(x). In each case
the output lists are prepared pointwise, and the activation
survives on the new list. See `liftDouble` and `prepareDouble`.

## 2. A descent for the special second slot

[TwoLevels](../../formal/FrontierResearch/SingleLinked1215TwoLevels.lean).

Take b=Q(U a), so x=A(a). Any maximal passage by Q(U a) on y
forces **two** consecutive neutral walks, ending at its exact
output, of combined cost less than the passage cost. Indeed
Q(U a)=U (U a) (U a). Its receiver U a always loses one,
so the inner route cannot be maximal. The terminal route uses
a maximal prefix by U a (a y) on R(y), then a neutral walk into
y. That prefix has an exposed live first slot a. If it uses a
terminal itself it already supplies the preceding walk into R(y).
If it uses the inner route, a passes R(y) maximally. Liveness
and the maximal-pass lemma force a cheaper walk into R(y)
ending at the same output. This is a proof by contradiction
using `level`. It does not assume U a (a y) itself is live.

Now choose the least possible self-pass cost k in section 1,
allowing a and all lists to vary with N fixed. The two walks
just obtained cost less than h. The landing fold costs at most n.
Either form of transport therefore gives, at A(x), a pair of zero
passes whose second pass alone costs strictly less than k. The
first zero supplies the comparison and liveness for the next
application of section 1. The new first slot x is live. This is
impossible by descent. The formal proof `noSelfA` uses induction
on k. The statement also excludes two consecutive walks into
R(A(a)) and A(a) with activation and combined cost below N.

Flat supplies exactly this prohibited case by `turnFlat`. For
example, if the square in Flat returns A(t) by head steps it
already fails the [lane test](balance.md). A neutral lift before
that outcome now fails as well.

## 3. What the other pivots would have to do

[Return](../../formal/FrontierResearch/SingleLinked1215Return.lean) · [UniformEnd](../../formal/FrontierResearch/SingleLinked1215UniformEnd.lean).

Return to general guarded b. The landing from section 1 must
give an actual path y →* R(v). Otherwise the extra lift gives
the forbidden two walks at A(x). Thus y prepares to A(x).
The neutral walk into y preceding a's pass cannot have two
zeros. Preparing both passes to A(x) would contradict section 2.
A loss on the first pass would require a maximal self pass, already
excluded by [`noSame`](../../formal/FrontierResearch/SingleLinked1215Successor.lean). This leaves
a maximal pass by y on Q(y) followed by a loss of one, possibly
a push. In particular R(y) has a peak on the input to that walk.

The fold Q(x) to R(y) preceding this peak can contain no neutral
lift. Its final lift followed by the peak, pulled back over any
head steps, would give an earlier encounter. Hence Q(x) reduces
to R(y) by head steps and has a peak on **S**, of cost at most k.
This is `reversal`.

Now use the incoming walk into R(x) and the neutral first pass
through x on q=Q(x). The latter ends on S, at that very peak.
A terminal cannot occur. A neutral final walk would meet the peak
on q, whereas a walk losing one would require a maximal prefix
giving a peak on R(x), meeting the incoming walk. Both would
be earlier encounters. On the inner route a cannot pass q
maximally because a is live and q has a peak. A maximal pass
immediately before a peak has a plain, hence dead, operator by
[`plainOnPeak`](../../formal/FrontierResearch/SingleLinked1215Uniform.lean).

Thus b passes a q maximally and a passes q neutrally. The guard
of b gives a cheaper neutral walk into a q with the very list
for that neutral pass. The result, called `Crossing`, consists
of this walk, the neutral pass on q and the peak on q, followed
by activation. The three counted costs are less than N. At this
point it would be incorrect to use the contact exclusion directly.
The square q need not have a unary head.

Finally follow a on the **other** input x to the neutral receiver
in section 1. At that node U c d the operator c acts uniformly
as K or as U on every input and is dead. All previous receivers
act uniformly as K and are dead. To see the last assertion, the
[cancellation test](cancel.md) offers as alternative a last lift
into the node applied to x. Carry it through the U contraction.
The rest of the landing fold either supplies a later last lift
or is a head path, along which the earlier one survives. In both
cases we have a last lift into R(v). Its cost bound follows
from deterministic activation cost on the actual shared list
by `priceLast`, even if this proof of a last lift came from a
different fold. The two-walk transport of section 1 now contradicts
section 2. Since a is live, the remaining receiver d must be live.
This is `forceUniform`.

## 4. A live operator preserves the successive peaks

[Series](../../formal/FrontierResearch/SingleLinked1215Series.lean) · [Regular](../../formal/FrontierResearch/SingleLinked1215Regular.lean).

Call a sequence of h peaks on matching lists, followed by activation,
a series of length h. Applying its source to the first operand
of the first list shortens a series of length at least two by
one, by joining the first two peaks. The total cost stays fixed.

**Lemma.** Suppose a live operator p passes v neutrally, followed
by a [band](contact.md) of h ≥ 1 peaks from v and one more peak
from the bottom of the band. Keep the final activation and a total
counted cost less than N. Then p v on the original input has a
series of length h+1 at the same total cost. The extra peak needs
no model or unary head.

Induct on the neutral pass cost. Strip a head step. The bare heads
K and U are dead and U with one argument strictly loses. At a
binary U the inner route has one maximum and one neutral passage.

- If the first slot is maximal, it is dead since it precedes a
  peak. It has a uniform model since the triple of the unary
  band source cannot be plain. Add its peak as another band layer.
  The receiver is live. Recurse on it and apply the resulting
  series to the pushed triple, removing one peak.
- If the first slot is neutral, the receiver is maximal and dead.
  Otherwise the maximal-pass lemma gives a cheaper neutral walk
  ending at that first-slot application. The neutral pass there
  and the band give a pending calculation, hence an earlier
  contact. The first slot must therefore be live. Recurse on it,
  prepend the receiver's peak and again apply to the pushed triple.
- At a terminal the unary head of v forces a loss of one by
  pushing Q(v) into v, and the prefix is maximal. Apply the
  original series to Q(v), obtaining one fewer peak on R(v).
  Prepend the prefix's peak. This gives the required length.

Each binary case also includes the initial U contraction. This
proves `stretch`.

Apply the lemma at the node U c d of section 3, now on q.
The neutral passage by a, followed by the peak on q, forces a
peak on a q. Here are the details. Across each preceding uniform
K receiver, a terminal is impossible. In the inner route a maximal
first-slot passage is impossible since that slot remains live
and is followed by the peak on q. The maximal receiver peak
can be joined to the peak obtained by induction, using R(q).
At U c d a terminal would either give the peak directly or put
a neutral walk before the peak on q. In the inner case d cannot
pass c q maximally. It is live and a neutral walk into the unary
c q is impossible. Thus c passes q maximally. Its peak from c q
to q is a one-layer band. The live d passes c q neutrally.
The lemma gives two peaks on d (c q), which join on R(q), as
required. The resulting peak on a q contradicts the incoming
walk there. This proves the pivot exclusion.

## 5. Remaining question

Both ordinary alternatives of [the three tests](contact.md)
supply the excluded pivot, using `turnJunction` and `turnFlat`.
The conditional implications `byCorner` and `closedByCorner`
therefore require just [`CornerTest`](../../formal/FrontierResearch/SingleLinked1215Regular.lean).
It asks whether the exceptional Meeting with its stated Corner
can be excluded. Its construction alone would not be a positive
pair. The result does not yet settle the fourth body for closed β
without η.

The proof plans cover the [special descent](turn-route.md),
[remaining pivot](return-route.md) and [live receiver](live-route.md).
