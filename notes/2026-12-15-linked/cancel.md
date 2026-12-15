# What remains after the maximal receivers

15 December 2026 · [C085](../../research/claims/C085.md) · [two cases](comparison.md)
· [square test](balance.md) · [formal statements](../../formal/FrontierResearch/SingleLinked1215Pivot.lean).

Use K x y → x and U a b z → b (a z) (z (z z)), with inert X and F.
Write Q(x) = x x and R(x) = x Q(x). In the problem a pass on
Q(t) must be followed by a pass on t, both by t, with positive
total gain. The output list of the first is the exact input of the
second. The chosen t must then activate its own X. Cost counts
grouped contractions before that activation. Gain counts operands
removed. Maximal means gain one under the exclusions below.

The [comparison](comparison.md) proves that a positive pair forces
a Junction or Flat. Each carries a threshold N. No event or encounter
costs **less** than N. This note sharpens **both** cases.

- **Junction.** Follow t through head steps and first slots of U.
  The chain must end at **U d** with d live and unguarded. Put
  x = U d t. Two consecutive neutral walks are required, first
  R(R(x)) to R(x), then R(x) to x. The second uses the two linked
  passes with **both gains zero**. The total cost of the three
  pieces is below N, excluding the final activation.
- **Flat.** At the actual neutral receiver b in U a b, one fixed
  f in {K,U} satisfies a z →* f z for all z. Either all earlier
  receivers act uniformly as K, or the same two neutral walks and
  two zeros are forced at x = b (a t) R(t). In the first case b
  is live. The maximal outer computation must take its terminal at
  this very U node. Both computations reach their respective
  duties with the original linking list as specified below.
- **Another restriction.** In Junction and also in the terminal
  case of the [receiver test](balance.md), x = U d B with d live
  and B guarded. Then d passes x neutrally, B passes d x maximally
  and the computation Q(x) folds to R(d x). A neutral walk from
  R(d x) ends at the input list for the pass by d. No preparation
  of d x can give x.

These are necessary conditions. A neutral walk has equal input and
output lengths. Each occurrence of two zeros includes a continuing
activation. Neither zero pair alone has positive gain. The conditions
in [SplitTest](../../formal/FrontierResearch/SingleLinked1215Pivot.lean) are **unproved**. No
projection or new closed β result is asserted.

## 1. Cancellation at the next operand

[Cancel](../../formal/FrontierResearch/SingleLinked1215Cancel.lean) · [Change](../../formal/FrontierResearch/SingleLinked1215Change.lean).

Use the [five Peak rules and wall test](comparison.md). A fold
consists of head steps and neutral walks R(y) to y, joined at
their exact lists. A wall is the blocked-expression certificate
relative to a fixed term T. A wall propagates backwards along folds.
The erasure test says that a certificate starting with a wall w
either gives a wall on application to w or folds to its target
after that application, at its original cost.

Suppose a certificate from p to y starts with z,w,E and ends on S.
A second certificate goes from y on S to x on D, followed by
activation. Their costs sum to at most N. Suppose w is a wall and
p z w is clear of the wall, meaning only that this whole term is
not a wall. Then **S = w,L** for some L and p z w folds to y w
from E to L at the cost of the first certificate.

Induct on the first cost. Head steps and K are immediate. At U y
the certificate supplies a maximal pass by z on y w with R(w)
pushed. The claim follows from the wall test on this pass, since
R(w) is a wall. In the binary U case write p = U c b. Its certificate
uses a maximal pass by b on c z, with R(z),w,E as list, followed
by a certificate from c with z pushed. Compose the latter with
the second certificate. This gives a certificate from c z. Apply
the induction first to the certificate from b (c z) with this
continuation, obtaining the fold to c z w and retaining w as the
first operand. Apply it again to c with the original second
certificate. The two folds compose after the first U step. A final
neutral lift immediately before the second certificate would be a
cheaper encounter, since the earlier certificate prefix costs at
least one. Removing that prefix makes the encounter cost strictly
less than N even in the equality case.

Here is the useful consequence, called `pay`. Let p pass x
maximally on w,E to S with activation of x. Suppose w is a wall
and p x w is clear. Require a preceding neutral walk with a fold
into p x w ending on E. This `Source` has no budget in `pay`.
The proof uses it only to establish liveness. The later applications
that count such a source state their own bounds. One of these
conclusions holds.

1. p is dead, p z →* K z for all z, and E=S.
2. p x w folds to R(y), followed by an actual neutral walk to y
   ending on S, where y →* x. Call this property `LastZero`.

Induct on the pass cost, at most N. A terminal gives the second
case by the wall test on its maximal prefix. Bare U would make
U x w a wall. In the inner case write p = U c b. Both passes are
maximal. Cancellation folds the computation to c x w and its
pass starts with w again. Apply induction there. A last lift carries
back through the fold.

Otherwise c acts uniformly as K, so c x →* K x. The maximal pass
by b on c x has a continuing certificate on c x. By
[uniformity](balance.md), b is dead and acts uniformly as K or U.
The hypothesis on R(c x) holds since R(c x) →* x with x live.
K gives conclusion 1. For U, head steps give

    p x w →* R(x) ((c x) w) R(w).

The reduced U pass supplies a strictly cheaper maximal pass by
R(x) on (c x) w, starting with R(w). Apply induction to that pass
with the preceding walk extended by the displayed head steps.
R(x) is live. Indeed the original wall test gives a fold to x.
Transport the preceding neutral walk through that fold, including
the preparation of the list for the activation. This rules out
conclusion 1 in the recursive call. Append (c x) w →* x to the
path after its last lift.

No estimate on the length of a uniform reduction was assumed.
The cost of any resulting fold between the same endpoints and
the same two lists is fixed when followed by the same activation.
Head reduction to bare X is deterministic. Subtract the final
activation cost from both totals. This proves the bound for the
last lift, including folds constructed using uniformity.

## 2. Following the chain

[Ending](../../formal/FrontierResearch/SingleLinked1215Ending.lean) · [Second](../../formal/FrontierResearch/SingleLinked1215Second.lean)
· [Fork](../../formal/FrontierResearch/SingleLinked1215Fork.lean).

At U a b receiving t on the inner route, b receives a t with R(t)
pushed. At every maximal such receiver apply section 1. The preceding
neutral walk is available on the square from the original shift,
and the earlier folds extend it. Clear expressions follow from the
wall test at Q(t) and backward persistence. As the chain continues,
either every receiver so far is uniformly K, or there is a last
lift to the current first-slot application. A later uniform K
contributes only head steps and keeps the list after removing
the pushed operand. A later nonuniform receiver supplies a new last
lift. This is the induction in `stripInner`.

A last lift to v forces two consecutive walks at v. Split its
fold at R(y) and transport the incoming walk to R(y). Prepare
y →* v in both walks. As in the [square test](balance.md), this
retains two pointwise preparations of the final list. The new
activation costs no more. The walk costs sum to at most the
incoming cost plus the fold cost. When this is below N, the inner
walk has two zeros. Losing on entry would require a maximal self
pass. Gaining on entry would give an earlier encounter. The inner
self pass and the comparison supplied by the first zero also give
the unguarded spine of C085.

In Junction the chain from t must end at K d or U d, by the
certificate on t. K d is impossible. Indeed the replacement
relation of the erasure lemma is also closed under taking a head
predecessor on each side. The verification in
[Erase](../../formal/FrontierResearch/SingleLinked1215Erase.lean) matches the two steps by
determinism. Along any chain ending at K d, applications to t and
to Q(t) are related by this replacement. At K d the input is
discarded. At U a b the induction relates a t and a Q(t), while
R(t) can be replaced arbitrarily because it is a wall. This
contradicts the required change at the Switch node.

The remaining endpoint is U d. The certificate on t descends to
one on U d, so d is live. Every receiver is maximal along the
chain by the Side argument in the comparison. They cannot all be
uniformly K. If they were, the maximal passage by t on Q(t) would
also descend to U d. A terminal is excluded at every such step
since a K head cannot pass its next argument. But U d strictly
loses. Hence a last lift reaches U d t. The incoming walk costs
less than the maximal passage in the shift. The fold cost plus
the remaining Side cost is at most the exit cost plus the original
certificate cost. Their total is below N. The two zeros force
U d t unguarded, thus d unguarded too.

In Flat stop at the actual neutral receiver found in
[Balance](../../formal/FrontierResearch/SingleLinked1215Balance.lean). Carry a last lift, if any,
through the firing of U to b (a t) R(t). The incoming walk costs
less than the first original pass, and the fold costs at most
the second. Otherwise all previous receivers act uniformly as K
and are dead. Liveness descends to U a b. Since a is dead, b
is live. The maximal outer pass also descends. It cannot take
the inner route at U a b, since that would force the live b to
pass a certified input maximally, contradicting the earlier encounter
exclusion. Hence b (a Q(t)) passes R(Q(t)) maximally and a neutral
walk ends on the original linking list S. In the self computation
b passes a t neutrally starting on R(t),S. Its output has length
|S|+1 and the final maximum through a consumes one. There is no
assumption that the two computations start on the same list.

## 3. The guarded second slot

[Pivot](../../formal/FrontierResearch/SingleLinked1215Pivot.lean).

Consider the two zeros for x = U d B with d live and B guarded.
Junction gives B=t. At a terminal neutral receiver in Flat the
[receiver test](balance.md) gives x=R(U t), so d=t and B=Q(U t).
Here U t always loses one, hence B is guarded by its second slot.

The self pass takes the inner route by the activation comparison
R(x) ≥ Q(x). Since d is live, a maximal pass by d would require
a strict delay d x > R(x) or a cheaper encounter. The comparison
transmitted to d excludes the delay. Thus the pass by d is neutral
and the receiver B is maximal on d x with R(x) pushed.

This maximal pass must use a terminal at some point. Apply
cancellation while following the guarded first slots. At a guard by
a strictly losing receiver no inner maximum is possible. The
terminal prefix gives a fold to R(d x) by the wall test. This fold
from Q(x) includes an initial U step, so Q(x) > R(d x). A
preparation from d x to x would give R(d x) ≥ R(x), contradicting
R(x) ≥ Q(x) and liveness of Q(x). Here the signs abbreviate the
activation relations of the comparison. The neutral walk follows
that fold with the original list for d, as asserted.

## Open tests

The new conditions do not show that the two zeros are impossible.
There is also the first alternative at the actual neutral receiver
in Flat, where the earlier receivers all act as K. The closed
implication `bySplit` requires eliminating the two cases of
`SplitTest`. The proof plans cover
[cancellation](cancel-route.md), [the endpoint](end-route.md),
[the neutral receiver](earlier-route.md) and [the second slot](pivot-route.md).
