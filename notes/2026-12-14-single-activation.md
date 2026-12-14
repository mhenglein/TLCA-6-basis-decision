# When a repeated block can pay for an argument

Use K and U a b z → M under [closed β](../research/problem.md). Write
R[z]=z (z z) and F₀=z, F_(h+1)=F_h F_h. Application associates to the left.

| Body M | Result |
| --- | --- |
| b (a z) R … R, at least two trailing copies | Always fails |
| b P₁ … Pₘ (a z) z, m positive, each Pᵢ perfect and P₁ nonleaf | Always fails |
| b (a z) R | Open. Any basis must admit the linked passes below |

A single leaf at the start of the leading list changes the second result.
In particular [b z F_h (a z) z](2026-12-14-single-beacon.md) works at all
heights from seven. No typing condition or η law is used.

## Passes and activation

In the [selected-origin semantics](../formal/FrontierResearch/SingleFollow.lean)
a pass through p on t takes p t with an operand list E to a selected t
with list D. Its gain is |E|−|D|. An active continuation from that copy
ends at bare X through a leaf in t. A raw term is live if some stack
permits such an activation. Write μ for its least activation length,
or infinity for a dead term. Use [C079](2026-12-14-single-fourth.md)
for the precise interpretation. Each clock comparison in Lean maps a
witness to one on a possibly different stack. In particular

    μ(p t) ≥ min(μ(p), μ(t)).

Closed completeness gives a pass on X from [F,F] to [] by
[obstruction](../formal/FrontierResearch/SingleFollowHead.lean).
Here X and F are distinct inert symbols. An upper bound of one on all
passes with this kind of continuation gives a contradiction. The arguments
below do not require all evaluations to terminate. A K head means that p
reaches K w with one stored operand on an empty stack.

## Two final copies

Let T[z]=A[z] (z z), where A is any nonempty block on z. The following
[syntactic test](../formal/FrontierResearch/SingleCycleTest.lean) suffices
to exclude M=D T T.

1. On paths to the chosen name charge −1 for left and +1 for right.
   Charge zero for right when the **whole current fork** was a left
   sibling at an earlier right step. Equal children by themselves earn
   no discount. Require each path to a or b in M to score at most −2.
2. In A require all paths to z to score at most one.
3. In D require the same test for z, permitting an occurrence of T to
   be counted as a leaf of cost zero. Alternatively allow D=b (a z)
   when A=z.

Induct on pass cost. At nonnegative gain p is dead or μ(p t)>μ(T[t]).
Either implies μ(p t)≥μ(t) since T contains only copies of t. At gain
one p t has a K head. Also at gain one, if A=z and t has a K head, p
is dead. The K head justifies the path discount as in
[C078](2026-12-14-single-shadow.md). A term that passed its earlier
operand cannot have that forbidden head when it is encountered again.
These hypotheses concern shorter passes with continuations supplied
by the rest of the walk.

**A walk inside T has nonpositive gain.** The left route loses one
before entering A. The middle route can gain one crossing A, then loses
one. On the rightmost route there are two passes, through A[t] on
Q=t t, then through t on t. If both gains were nonnegative, the first
comparison gives μ(T[t])≥μ(Q). The second gives μ(Q)>μ(T[t]) since t
is live. Q has a finite activation through the selected copy, so this
is impossible. A loss of at least one therefore offsets the possible
gain of one. When A=z and t has a K head, only the strictly losing
left route is available.

For a walk in D both final copies are still pending. The ordinary
prefix allowance of one yields a strict loss. In the exceptional
prefix b (a z) both b and a must attain gain one to break even.
If a is live, the strict clock comparison for a t passes through
the call to b. If a is dead, a t has a K head at equality and b
must be dead as well. For a walk entering the first T the second T
is still pending, so the receiver must be maximal to break even.
For the last T a nonnegative gain still requires a nonnegative
receiving pass, which transfers the clock comparison. Restoring the
U step makes the delay strict. Equality in the gain bound can only
arise on this last route and transmits the K head. The first two
saturation cases of U break even at most and lose strictly,
respectively, by the two bounds of −2. Bare K is dead. See
[the induction](../formal/FrontierResearch/SingleCycleBody.lean).

For D=b (a z) followed by one or more T the extra block makes the
ordinary prefix test pass. Thus **three or more copies of T** always
fail under condition 2. For T=R the exceptional clause also covers
exactly two. [SingleCycleLists](../formal/FrontierResearch/SingleCycleLists.lean)
proves both unbounded conclusions.

## The leading list

Consider M=b P₁ … Pₘ (a z) z. Require m≥1 and P₁ to be any nonleaf.
Let ρ be zero on a leaf, one on a nonleaf perfect tree and otherwise
max(ρ(left)−1,ρ(right)+1). Require ρ(Pᵢ)≤m−i+1, numbering from one.
[SingleTwinProof.negative](../formal/FrontierResearch/SingleTwinProof.lean)
gives a computable exclusion. Perfect trees of independent heights
satisfy the cost condition.

The key is that a maximal passage through a square prevents the
next square up from breaking even. Here is why following only the
selected descendant is insufficient. After firing U its other copies
may become operators. We need to know something about the same term
when **one** input is replaced.

Fix an arbitrary term W. Say that a term stops if it head-reduces to
W on some stack. A stopped term stays stopped under further application.
Pair raw terms by retaining their constructors, with permission to
replace any subterm on the second side by a stopped term. A step on
the first side is matched on the second or that side already stops.
At a primitive redex either a prefix stops or all relevant constructors
survive, in which case the rule copies the relation. See
[SingleTwinSim](../formal/FrontierResearch/SingleTwinSim.lean).

Prove the gain bound one together with the following assertion at
equality. For every pair p,p′ and t,t′ as above, p′ t′ stops or
the two applications reduce on the empty stack to matching forms

    K t, K t′       or       U t, U t′       or       U d t, U d′ t′.

The two intermediate operands d and d′ may differ. The proof also
retains a [paired certificate](../formal/FrontierResearch/SingleTwinEnd.lean)
for each maximal passage. It records matched head steps, K, U, and
a U pair with a recursive certificate for its first operand. An escape
still transports an activation on the first side with its full cost.
Only that side has to supply the actual selected pass. The
[composition lemma](../formal/FrontierResearch/SingleTwinJoin.lean)
is simultaneous with the gain induction, on the sum of costs. The
terminal occurrence of z passes through the receiver. The inner
occurrence uses composition through a and the receiver. Firing U
or stripping a head step reduces the induction index. For an escape
inside the first operand the composite need not stop there, so the
proof still uses the shorter pass through the receiver with the
changed argument. This avoids assuming that the receiver must
inspect a particular copy.

Suppose v=q q has a maximal pass on its right child and W=v v passes
on to it. Use W itself as the stopping term. The identity simulation
on q,q gives a form for v. Escape is impossible by the arity comparison
or by repeatedly shortening an activation from W with a stack. K q
cannot pass the other v. U q strictly loses at the second slot.
In the remaining case v reaches U d q.

If C stops, so does every block evaluated at C by following its left
spine. Set Z=P₁[C]. Rerun the paired assertion replacing just the
second q in q q by Z. By determinism q Z either stops or reaches
U d′ Z. In either case q Z with one more operand stops. Thus v C
stops, since firing its U exposes q P₁[C] with more arguments.
Now every nonleaf block evaluated at v stops. If its left child is
nonleaf use induction there. If both children are leaves the value
is W. Otherwise the right child stops and the implication for v C
applies. In particular P₁[v] stops. Firing W therefore returns to
W with some stack in positive time. A live activation would give
one strictly shorter, impossible. This [loop proof](../formal/FrontierResearch/SingleTwinLoop.lean)
uses no restriction on the left spine of P₁ beyond being a nonleaf.

These alternatives prove the required strict loss. Induction up each
perfect tree now bounds the total gain by one. In a nonperfect fork
use the recursion for ρ. Within the leading list, selecting a block
can gain one through the preceding receiver, then pays for all later
blocks and the two remaining operands. The cost inequalities make
this route nonpositive. This closes the simultaneous induction.

With P₁=z and P₂=F_h at 1≤h≤8, special open controls can instead gain h−1
before continuing to X. The [tagged tests](../results/single-twin.txt)
record the exposure and the final activation through h=8. These
tests alone give no closed basis.

## One trailing right triple

Change the rule to M=b (a z) R[z] with R[z]=z (z z).
The preceding two arguments both lose essential hypotheses.
The [four-copy reduction](2026-12-14-single-fourth.md) leaves exactly
this case open.

Write Q=t t. If there is a projection pass through p on X from
[F,F] to [] of cost N, then there exist a raw t, stacks E,S,D and
passes through t as follows.

| Argument | Initial stack | Final stack | Cost |
| --- | --- | --- | --- |
| Q | E | S | i |
| t | S | D | j |

The second pass continues from t,D to bare X. We have i+j<N,
excluding the cost of that continuation. The gains in order are
(1,0), (0,1) or (1,1). All of t,Q,R[t] are live and μ(Q)≤μ(R[t]).
There is a further certificate for the **second** pass. Strip forced
head steps. At every partial U a b the passage uses the inner
route. The receiver b passes a t on stack R[t],E′ to S′, with

    |S′| = |E′| + d,
    μ(a t) ≤ μ(b (a t)),       μ(a t) < μ(R[t]).

Continue through a on t with S′. At bare K the certificate ends
with zero defect. At bare U it ends with a pass through the next
operator y on t z, from R[z],E′ to S′, with the same length formula.
The nonnegative defects d sum to one minus the second gain, at most
one. [Spine and Earn](../formal/FrontierResearch/SingleRightTrack.lean)
give the exact inductive clauses, including all stack changes.

The [proof](../formal/FrontierResearch/SingleRightEvent.lean) returns
either such an event or a bound on the current pass. In the bounded
case the gain is at most one. At nonnegative gain μ(p t)≥μ(t).
If also μ(p t)≤μ(R[t]) and R[t] is live, the pass has the stated
spine. The hypothesis about the clocks rules out entering the outer
block at nonnegative gain, since the receiving pass would transmit
the comparison with R[t] and the U step would make it strict.
At a partial U on the inner route the receiver transmits the clock
comparison to a t. Even if an activation comes from the terminal
block instead, the shorter activation of R[t] permits descent on its
cost. In R[t] itself only the rightmost occurrence can yield a
positive gain. Both intervening passes must then be nonnegative.
The first forces μ(Q)≤μ(R[t]), so the second has the recorded spine.
An event already returned by a shorter call suffices. The theorem
asserts existence with the stated cost bound. It supplies neither
global minimality nor an explicit embedding in the original trace.

[SingleRightFilter](../formal/FrontierResearch/SingleRightFilter.lean)
rules out reaching a partial K, a one-argument U or an inert name on
the stripped spine. A receiver whose every pass loses strictly is
also impossible there, including receivers reducing to K w or U w.
At least one live receiver with the above data exists. The separate
existential assertion about this receiver does not identify its
position or supply a fresh activation on the displayed stack.

[Direct tests](2026-12-14-single-event.py) show why weakening positive
gain to zero is risky. Tagging the three occurrences separately gives
rightmost returns with gains (0,0), (0,−1) and (−1,0), and middle
returns with total gain zero. None meets the strict inequality.
**Can the two linked passes actually have positive total gain?**
Ruling them out would exclude the last case by the projection theorem.
Constructing such passes would still require a bridge to a closed
program.

## Checks

* [Price control](2026-12-14-single-price.py) and [results](../results/single-price.txt).
  On 6,045 visits including duplicates, this test alone fires 811
  times, C079 alone 54 times, and both 36 times.
* [Leading control](2026-12-14-single-twin.py) and [results](../results/single-twin.txt).
  Of 4,489 pairs, 1,081 satisfy the new exclusion.
* [Event results](../results/single-event.txt) give eleven tagged
  controls and 22,869 smaller trials. A timeout is always unknown.
  The first two scripts also try finite head evaluations. For
  nonempty residual stacks see the [separate padding argument](2026-12-14-single-returns.md).
