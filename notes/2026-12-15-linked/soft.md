# Excluding the last receiver

15 December 2026 · [statement and evidence](README.md) · [plan](soft-route.md)
· [preceding reduction](layers.md) · [Lean conclusion](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean).

**Theorem.** Use the two rules K a b → a and
U a b z → b (a z) (z (z z)). Let Q(t) = t t and R(t) = t Q(t).
If t passes Q(t) from E to S, t passes t from S to D, and the
final t activates on D, then |E| ≤ |D|. In particular this pair
of rules is incomplete for closed β-conversion.

The proof below completes the argument in the linked notes.
The new observation is that a supplied operator which acts like K
has only three phases under iteration of R. Only one phase can
pass an argument. This gives a way to transport **two** neutral
walks through an arbitrarily long chain. The final contradiction
uses both walks.

## 1. Starting point

A [pass](../../formal/FrontierResearch/SingleFollow.lean) from E
to D starts at p x with operand list E and follows the indicated
argument to an uninspected copy of x with list D. Other copies may
run. The first operand is at the front. Activation of x on D
means reaching bare X from an occurrence in x. A term is live if
it admits such an activation on some list. Cost counts grouped
head contractions. In comparing earlier events we omit the cost
of the final activation. We say a passage is maximal or neutral
when |E|−|D| is one or zero, respectively. A neutral walk at x
goes from R(x) to a chosen copy of x with gain zero. It may use
any of the three copies.

Here are the consequences of the preceding lemmas used below.
All the comparisons are at the cutoff in the relevant lemma.

* By [C085](../../formal/FrontierResearch/SingleRightEvent.lean),
  a pass with activation gains at most one unless there is a
  strictly cheaper event. A positive linked pair therefore gives
  an event, even if no individual gains or clock assumptions are
  supplied. Indeed either there is an earlier event or the two
  upper bounds force both gains to be nonnegative. The comparison
  on the first gives the clock for the second, whose spine is
  then recorded by C085. Equivalently use
  [allLinked](../../formal/FrontierResearch/SingleLinked1215TwoInputs.lean) after excluding events.
* The [cost descent](regular.md), [contact test](constant.md),
  [choice of occurrence](variable.md), [two-input argument](inner.md)
  and [layer reduction](layers.md) suffice to reduce event exclusion
  to ruling out `LayerCase`. Formally these are the implications
  from `LayerTest` through `onlyLayers`, `bySole` and `noEvent`.
  The earlier lemmas prove the implications, without assuming the
  present exclusion.
* Start with `LayerCase x z M`. In what follows N = M−1,
  the **smaller** cutoff of `SecondCase x z N`. No event or ordinary encounter costs less
  than N. We have the [shield](../../formal/FrontierResearch/SingleLinked1215Prefix.lean) at N.
  It applies to a neutral self pass of cost less than N with
  activation, a live triple and the clock R(t) ≥ Q(t). A ≥ B
  means that for each activation of A there is an activation of B
  at no greater cost, possibly on a different list. Strict
  inequality requires a strictly lower cost.
* A [peak](../../formal/FrontierResearch/SingleLinked1215Peak.lean) certifies a maximal route
  to an activated target. A tier at p on a given list means
  such a peak from p followed by activation within the indicated
  peak budget. A [fold](../../formal/FrontierResearch/SingleLinked1215Press.lean) follows head
  steps and neutral walks from R(q) into q. The latter are called
  lifts. Lists at adjacent stages agree. A peak comes from a
  guarded head. Two consecutive neutral walks at R(p) and p
  ending in activation force p to be unguarded and the inner
  walk to consist of two neutral linked passes
  ([twoWalks](../../formal/FrontierResearch/SingleLinked1215Prepare.lean)).

Write Y = U x z, W = Q(Y), B = x Y, C = x W. The previous
reduction gives a live x, W →* B and an action of z of the form

    z a →* U (c a) (R(a))    for every a.

Only this last layer will be used. A neutral walk at R(Y)
ends on a list L. The first neutral pass by Y is a maximum
by z on C from R(W),L to O, then a neutral pass by x on W
from O to S. The second is a neutral self pass by Y from S to
D with activation of Y there. Write i for the cost of the first
walk, b for the maximum, j for the pass by x and k for the self
pass. Then i + (b+j+1) + k < N. We keep all these lists.

## 2. A stronger K invariant

[Uniform](../../formal/FrontierResearch/SingleLinked1215Uniform.lean), [Change](../../formal/FrontierResearch/SingleLinked1215Change.lean)
and [CycleK](../../formal/FrontierResearch/SingleLinked1215CycleK.lean). Write H for the syntactic class `KForm`, the least
class containing K and closed under reverse head steps and
forming U a b with a,b in H. A term h in H is dead and
h t →* K t for every t. Every pass by h removes exactly
the first operand, leaving the tail literally unchanged.
Induct on H. At U a b the inner branch first passes through b
on a t with R(t) at the front. This gives the original list
for a. The terminal branch is impossible since b (a t)
reaches K (a t), which cannot pass its next argument.

The uniformity proof gives membership in H whenever its
primitive is K. In the pair case this conclusion needs K at
both children. In the branch choosing a primitive U it is
vacuous. Keeping this evidence through the three alternatives
in [the receiver argument](layers.md) gives R(B) in H,
as recorded by `Pattern.strictK`.

H is invariant in both directions under the preliminary head
contractions `Shrink` in subterms. For the forward direction,
synchronize a head step with the contraction. It is either
already taken or remains one head step. For the reverse direction
expand each head step before the preparation, using
[expandStep](../../formal/FrontierResearch/SingleLinked1215Probe.lean). At a final K or U
pair, expose that head in the unprepared term and use induction
on its slots. Thus R(W) is also in H.

We may now use an operand w of any of three forms.

1. w belongs to H.
2. w →* K a with a in H.
3. w →* K a, a →* K b with b in H.

R carries these cases to 3, 1 and 2 respectively. For case 1
use R(w) →* K (w w) and w w →* K w. The other two cases
use R(w) →* a. Only case 1 allows w to pass an argument.

## 3. Operational preparation

[Soft](../../formal/FrontierResearch/SingleLinked1215Soft.lean), [SoftAct](../../formal/FrontierResearch/SingleLinked1215SoftAct.lean)
and [Feed](../../formal/FrontierResearch/SingleLinked1215Feed.lean). In addition to preparing
subterms by head steps, allow replacing U a h by a when h is
in H. **This is a directed simulation.** We never identify the
bare terms by β or by η.

Each pass persists after preparation of the operator, operand
and initial list, with a correspondingly prepared result list
and no greater cost. Induct on cost, following the walk through
the body at each primitive. In the new case, a head step on
U a h t leads to h (a t) R(t), which prepares to a t.
For a pass by U a h, its only possible route first passes
through h, leaving exactly the original list for a. The
corresponding assertion for activation follows by induction on
the preparation. An X of U a h must come from a, since h
and U are dead. Its passage also keeps that list. The same
argument along the body proves transport for neutral walks.
Peaks with unchanged source and target allow preparation of
their input lists. These statements may be iterated.

Write F₁(p,E,n) for a neutral walk at p costing at most n
and ending on a preparation of E. Write F₂(p,E,n) for neutral
walks at R(p) and p, in that order, with the actual middle list
in common, ending on a preparation of E and costing at most n
together. With activation on E, F₁ implies R(p) is live.
F₂ additionally excludes a guard at p by `twoWalks`. The
activation transports to the prepared list. In the formalization
`Revised` relates the old endpoint to this new, equal-length
endpoint. The two walks share one literal middle list in each
run. The endpoint may change between runs.

Allow folds to use operational preparations at zero **accounted**
cost. A fold from p,E to q,S with budget c carries F₁ or F₂
to the corresponding statement at q,S with budget n+c.
For a preparation use the simulation on both walks in sequence.
For a lift into q, use the incoming walk at R(q) and transport
the new walk at q to start on its actual output. Thus even
F₁ becomes F₂ at a lift. The cost is an upper bound and one
cannot run this transport backwards.

## 4. Where the second walk comes from

[SoftPress](../../formal/FrontierResearch/SingleLinked1215SoftPress.lean) and
[LayerFeed](../../formal/FrontierResearch/SingleLinked1215LayerFeed.lean). Suppose a peak
from p on w,E ends at y on S with activation, with w in the
three cases of §2. Then p w,E folds to y,S within the peak
cost. Induct on cost as in [pressing](comparison.md). At K
take a K step. At U the operand w must pass and so is in H.
Its output is exactly the tail. Remove the wrapper U y w
by §3. At a pair press the upper maximum with R(w) and the
lower one with w. A final lift is retained.

One operand deeper, if a peak from p on a,w,E reaches y
just before another peak from y, its output must be w,L.
Moreover p a w,E folds to y w,L. The proof is the
[cancellation](cancel.md) induction. A lift as the last
operation of the upper peak would give an earlier ordinary
encounter with the lower peak. At U use the preceding paragraph
on R(w). At a pair cancel first above the composition of
the two lower peaks and then above the last one.

It follows that a maximal pass by a live or guarded operator
p on y from w,E to S with activation and F₁ at p y w,E
gives F₂ at y,S. K and U are neither live nor guarded.
In the inner branch both passages are maximal. The receiver
is dead by the uniformity argument for a maximum followed by
a peak. The first slot inherits liveness or a guard. Cancel
as above and recurse there. The terminal branch gives a
maximum followed by a neutral walk. Press the maximum, then
use the lift to obtain F₂. This is `softLocked`.

Now R(Y) steps to z C R(W). Press the maximum by z on C,
using R(W) in H. The given walk at R(Y) provides F₁, so
R(C) is live. Return to the **original** peak from z C,
which has head path to U (c C) (R(C)). If its last operation
is a lift, the preceding paragraph on folds already gives F₂.
Otherwise remove head steps until the displayed pair is
exposed. The upper maximum is by the live R(C) and has
R(R(W)) first. Apply `softLocked`, then press the lower
peak with R(W). This proves **F₂(C,O,i+b)**. No induction
on the length of the chain in z is needed.

The self pass at Y also makes R(Y) live and gives the clock,
using the preceding neutral pass. It supplies `Ready x Y N`
by following the first slot. This condition records R(Y)
live, the comparison R(Y) ≥ x Y, clearance from the blocked
terms after a head step, and a nonlosing activated pass on Y.
These data comprise [SecondCase](../../formal/FrontierResearch/SingleLinked1215LayerFeed.lean).

## 5. What can happen at the final square?

We must exclude a [contact](contact.md) ending at W on S,
also after a preparation of S. Such a contact is a neutral
walk into a term followed by a pending passage. A pending
passage is a neutral pass followed by a band of maxima down
to W, allowing already supplied operands or preceding maxima
as in [Pending](../../formal/FrontierResearch/SingleLinked1215Prefix.lean). The walk, pending
passage and reserved self cost k must total less than N.

**The alternatives at W.** The [self calculation](../../formal/FrontierResearch/SingleLinked1215NoSource.lean)
gives one of the following.

1. W has a tier on S with budget k.
2. W →* R(v) where **v →* U Y**, so W →* U Y Q(v).
   It is essential here that the reduct of v is the unary
   application U Y.

To see this, decompose the self pass into a maximum by z
on B followed by a neutral pass by x on Y. A maximum by
the live x is impossible by the clock. In particular
R(Y) > B. Here and below > is the strict comparison of
activation costs defined in §1, as in `Later`. Apply the [neutral descent](balance.md) to B.
No incoming walk at B is available. We need only its landing,
so omit the assertions about uniformity of x. Press each maximal
receiver against R(Y). At the first neutral receiver, apply the
ordinary band lemma using the shield at Y. The alternatives are
a fold to U Y, to Y, or to R(v) with v reducing to K Y or U Y.
The terminal route is too slow by the clock.

A return to Y, including the K Y alternative, is impossible.
A pure path would put R(Y) in H by §2. At a last lift into q
with q →* Y we would have B ≥ R(q) ≥ R(Y), contradicting
R(Y) > B since B is live. A pure path to U Y would put
R(U Y) in H, hence Y in H, although Y is live. A last lift
there contradicts the absence of neutral activated walks at a
unary head. This leaves R(v) with v →* U Y. A pure path
gives alternative 2 since W →* B. Otherwise the last lift
enters q preparing to R(U Y). By
[forcedFirst](../../formal/FrontierResearch/SingleLinked1215Return.lean) the neutral walk
at q must start with a maximum. Indeed the other two-zero
case would contradict [noSelfA](../../formal/FrontierResearch/SingleLinked1215TwoLevels.lean).
Pull this peak back up the fold to B. An intervening lift would
be an earlier ordinary encounter. Compose with the maximum by
z to obtain alternative 1 on precisely S.

**Excluding the contact.** In alternative 1 the tier transports
to every prepared S. A contact followed by this tier is forbidden
by [noExtended](../../formal/FrontierResearch/SingleLinked1215Corner.lean).
In alternative 2 write W →* U Y Q(v), keeping v →* U Y.
Use the [dead-contact argument](../../formal/FrontierResearch/SingleLinked1215DeadContact.lean).
Choose a shortest incoming walk to the same pending passage.
The earlier [corner analysis](constant.md) still applies through
the choice K W or U W. At K W it would give a live contact
square strictly slower than R(W), impossible since R(W) is dead.
For U W the needed comparison R(W) ≥ the contact square holds
vacuously. Apply [fromVariable](../../formal/FrontierResearch/SingleLinked1215Variable.lean).
There are two ways this can finish.

* In the inner case there are two neutral walks as in §1 at
  W V. There is a neutral pass by W on V followed by a peak
  from V to W. The head of V is a U pair with a unary first
  slot. Removing the head steps of W exposes U Y Q(v). On the
  inner route Y cannot be maximal before the peak, since such
  an operator is dead. Y is live. Thus Y is neutral and the
  [two-input guard lemma](inner.md) applies to Y V using the
  self pass at Y. The maximum by Q(v) transmits the guard to
  W V. On the terminal route the walk cannot be neutral just
  before the peak. Its preceding pass is therefore maximal and
  also gives a guard. Both contradict the two walks.
* In the outer case [onlyLeft](../../formal/FrontierResearch/SingleLinked1215Choice.lean)
  and [beforeZeros](../../formal/FrontierResearch/SingleLinked1215Quiet.lean) give a pair
  of neutral passes with activation at T = U W z′. They supply
  a clock and live R(T), with a neutral pass by W on T.
  Again expose U Y Q(v). Y must be neutral on T since it
  is live and has the clock comparison. The maximum by Q(v)
  gives consecutive walks at R(Y T) and Y T by
  [twoVariable](../../formal/FrontierResearch/SingleLinked1215Variable.lean). Also
  R(T) > Y T. Since Q(v) is guarded, pressing its maximum
  against R(T) gives a fold to R(Y T), after a U step, hence
  R(T) > R(Y T). With both comparisons, clearance and the
  shield at T, [insideLast](../../formal/FrontierResearch/SingleLinked1215LastReturn.lean)
  makes Y T prepare to R(U T). The two walks are now
  impossible by [noPreparedZeros](../../formal/FrontierResearch/SingleLinked1215Return.lean)
  since T is live.

This proves [quietSecond](../../formal/FrontierResearch/SingleLinked1215SoftPrefix.lean).
The two subcases in [ExactTriple](../../formal/FrontierResearch/SingleLinked1215ExactTriple.lean)
do not assume that R(W) is live. This matters because the usual
shield at W would demand exactly that hypothesis.

## 6. Following the neutral pass by x on W

[NoLayer](../../formal/FrontierResearch/SingleLinked1215NoLayer.lean). We have F₂(C,O,i+b),
the activated neutral pass by x on W, R(W) in H, the
no-contact condition of §5, and readiness on the other input Y.
Follow this pass by induction on its cost. A head step preserves
these properties at the new operator. K and unary U cannot be
neutral. At bare U the application is guarded. Entering the
terminal R(W) would make it live.

At a pair U a d there are two possibilities. If d is maximal,
press against R(W) and carry both walks by the fold. Continue
with the neutral pass by a. Readiness on Y descends to a.
If d is neutral, a is maximal. This makes a act uniformly as
K or U with a primitive model on the actual list. The proof
is [twoInputCanon](../../formal/FrontierResearch/SingleLinked1215TwoInputs.lean) with the
terminal case excluded by dead R(W), in place of a following
peak. The upper receiver of any inner maximum must be K or U.
Choosing U would violate clearance on Y. This gives the first
layer of a band.

### The band induction

[SoftNeutral](../../formal/FrontierResearch/SingleLinked1215SoftNeutral.lean). Suppose p
passes v neutrally from L followed by w,E. There is then a
band from v down to W on a preparation of S, with the list
L of recorded triples. In a one-layer band v has a unary
head on W and gives a peak to W. Adding a peak from v′ to v
requires a primitive model for v′ on its actual input and
prepends R(v) to L. The operand w is one of the three forms
of §2. The term p v with L and then w supplied has F₂ on E.
The sum of its walk budget, neutral cost, band cost and k is
less than N.

Induct on neutral cost plus band cost. Head steps reduce it.
At a pair the maximal first-slot case adds a layer to the
band and recurses on the neutral receiver. Its primitive model
comes from [bandCanon](../../formal/FrontierResearch/SingleLinked1215Neutral.lean). Otherwise
cancel the maximal prefix, keeping L and w. The proof of
[softPrefix](../../formal/FrontierResearch/SingleLinked1215SoftPrefix.lean) follows §4 with
the pending passage taking the place of the lower peak.
For U with L empty press on R(w). With L nonempty apply
the next recorded operand and recurse. At a pair first prepay
the next peak and then cancel the lower one. A final lift
would be the forbidden contact of §5. Transport F₂ along
this fold and continue with the neutral first slot.

For a [terminal choice](../../formal/FrontierResearch/SingleLinked1215SoftTerminal.lean),
a neutral walk at v is impossible because v has a unary head.
The walk must be the push of Q(v) at cost zero. At one layer
press the preceding maximum on w and transport F₂ to R(v).
If v →* K W this reduces to W, making R(W) live. If
v →* U W we obtain two neutral passes at a term preparing
to R(U W), impossible since W is live. With more layers,
the push and the next maximum combine with the remaining
maxima by [offLeft](../../formal/FrontierResearch/SingleLinked1215Band.lean). Press on
w to deliver the walks to W itself, again impossible.

The remaining case is [bare U](../../formal/FrontierResearch/SingleLinked1215SoftBare.lean).

* At one layer U v w is guarded by the peak from v.
* At two layers write L = [R(y)]. U v R(y) w goes to
  R(y) (v w) R(w). The primitive model for v on w followed
  by the actual list returns that list exactly. This is
  immediate for K. For U, w must pass and hence belongs to
  H. The pass by w removes just the first operand, and the
  U pass restores the next operand in front of the tail.
  Thus v w prepares to y in either case. Prepare the neutral
  pass by R(y), its output list, the last peak and the final
  activation in order. Carry F₂ to R(y) y R(w). The
  no-contact condition is stable under this further preparation.
  This is a strictly smaller instance with one layer.
* At three or more layers a U model is impossible by
  [noModelU](../../formal/FrontierResearch/SingleLinked1215Bare.lean), since another
  unary layer follows the next peak. A K model combines
  the top peak with the next one. The head of y and that
  of its child are both unary, so the new receiver R(y)
  can only take the terminal route by
  [stackedEnd](../../formal/FrontierResearch/SingleLinked1215Band.lean). The terminal
  argument permits the first recorded triple to have changed,
  with the rest of the prefix intact.

This exhausts the cases. Costs of newly transported walks are
bounded by the old walk budget plus the removed prefix. The
remaining neutral and band costs decrease together. The self
cost k remains reserved for §5. No final activation is charged.

## 7. Conclusion

The contradiction gives `noSecond` and hence `noLayer`.
The earlier implications now give `neverEarn` for every
natural cutoff. [linkedBound](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean)
is the asserted inequality without extra gain, clock or spine
hypotheses. By C085, closed completeness would give just such
an event. The bound also rules out an active pass of gain two
by any operator. The [finite classification](answer.md)
uses the earlier four-copy reduction. It makes no assertion
that the restriction to one repeated parameter is decidable
at arbitrary multiplicity.
