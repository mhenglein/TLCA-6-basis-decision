# The same receiver in two computations

15 December 2026 · [setting and notation](README.md) · [the earlier descent](second.md)
· [C085](../../research/claims/C085.md).

## Result

Keep K and U a b z → b (a z) (z (z z)). Write Q(t) = t t and
R(t) = t Q(t). We seek a pass by t on Q(t), followed by a pass by
the same t on t, with positive total gain and a continuing activation
of the last t. Here gain means the number of operands removed. We
count grouped contractions. All stacks below are actual lists with
the next operand first. An activation must reach bare X from inside
its source. Stacks can themselves contain X.

**Necessary comparison.** If a positive linked pair exists, one of
the following situations occurs. In both we have a term y, a pass
by y on Q(y) gaining one, and a neutral walk through R(Q(y)) to
Q(y) **ending** on the exact output list of that pass. The walk
starts on the list returned by the prefix passing R(Q(y)). This
list has the same length as the endpoint and can differ from it.

1. In an earlier computation R(y) enters y with zero gain and goes
   straight into the maximal certificate defined below. In this case
   y is guarded. The pass on Q(y) gains one, then exiting Q(y) costs
   one operand. The exit uses either the left y or a loss-one pass
   into the right y. This is called a **Junction**.
2. In a first positive pair the pass on Q(y) gains one and the
   pass on y has zero gain. This is called **Flat**. In this case
   y is unguarded. Both alternatives below remain possible in our
   reduction of Flat. In its Switch case the pass by a on y has
   gain zero.

In each situation, strip head steps on y and follow the first slot
of U while the pass on Q(y) takes the inner occurrence. At some
U a b it takes the terminal triple. Compare that same node in the
two computations. Use q = Q(y) and w = R(y).

| Input supplied to U a b | What is required |
| --- | --- |
| y | b passes a y with w pushed onto the current list. |
| q | b (a q) passes R(q), gaining one. A neutral walk then enters q. |

One of these **necessary restrictions** applies at that node.

- **Switch.** The first row gains one through b. The term b (a y)
  cannot pass **any** operand, on **any** stacks, even after the
  replacements defined below. In particular a cannot be K x.
  The second row therefore needs a change outside those replacements.
  The list after b passes a y has the original length before w was
  pushed. It need not be the original list.
- **Defect.** Only in Flat, the first row can instead gain zero through
  b. Then a cannot activate X on any stack, b can, and a y head-reduces
  to K y or U y. The remaining pass by a on y gains one.

In particular a Junction at y = U (K x) b is impossible for every x,b.
No assumption about a different rule with a terminal square is used.
This is a disjunction of necessary conditions, **not** a construction
or a proof of exclusion. The exact outstanding tests are
[ComparisonTest](../../formal/FrontierResearch/SingleLinked1215Flat.lean), with `priceQ`,
`priceFlat`, `noLinked` and `byComparison`. The last two have a
hypothesis still to be proved. An open witness alone would not supply
a closed projection under [β without η](../../research/problem.md).

## 1. Clocks and guarded terms

Write `Earn N` for existence of a positive pair with i+j **below** N.
At a least event of cost N = i+j we therefore have `¬Earn N`. More
generally, assuming `¬Earn N`, every activated pass of cost at most
N gains at most one. Every activated walk through R(x) of cost below N
gains at most zero. A nonnegative pass by p on x also gives
μ(p x) ≥ μ(x). The minimum-cost notation is shorthand. Throughout,
μ(v) ≥ μ(u) means `After v u`. For every activation of v on every
list there is an activation of u on some list with no greater cost.
The strict sign means `Later`, requiring a strictly cheaper witness.
In particular `ahead p y` abbreviates `After w (p y)`. Neither
comparison requires that the new list be the old one. A strict
self-comparison rules out liveness. It is vacuous on a dead term.
The actual lists in a walk or a pass remain compulsory throughout. These facts are from [C085](../../formal/FrontierResearch/SingleRightEvent.lean).
Here and below the budget excludes the activation after the indicated
route. Include any intermediate passes that are being joined.

Consider [Guard](../../formal/FrontierResearch/SingleRightFilter.lean).
It includes K x, U x, names and head predecessors. U a b is guarded
if a is guarded or all passes by b strictly lose. If a guarded p
gains one on x, follow the inner route at U a b as long as possible.
Both subpasses must gain one. Hence the strict-loss alternative at b
is excluded and a is again guarded. A guarded bare head cannot finish
this descent. A terminal must occur. Its prefix gains one and its walk
on R(x) is neutral. The prefix clock, the U contraction and the clocks
up the inner route give μ(p x) > μ(R(x)). The shorter neutral walk
ends on the original final list.

**Lemma.** A guarded y cannot gain one on itself with activation
within the pass budget.

Otherwise take a cheapest such pass. The preceding result puts
μ(q) > μ(w) and supplies a shorter neutral walk in w, ending on
the same list. That walk must enter q. A nonnegative pass on q would
give μ(w) ≥ μ(q). A loss requires a gain-one pass on y inside q,
strictly cheaper than the chosen pass, with the same continuation.
Both are impossible.

For any neutral walk in w with guarded y this removes the loss-first
case. Two zeros would force the unguarded spine of C085. Thus the
pass on q gains one and the exit costs one. Apply the guarded result
to this gain-one pass. We obtain μ(w) > μ(R(q)) and a shorter neutral
walk in R(q), ending at the list used for the exit. The proof can
be repeated while the new input remains guarded. Each repetition
strictly reduces the walk cost even after adding the exit cost to
the activation. See [Gate](../../formal/FrontierResearch/SingleLinked1215Gate.lean), especially
`noGuardMax`, `shift` and `forced`.

## 2. A certificate of gain one

We adapt the inner composition in
[SingleTwinJoin](../../formal/FrontierResearch/SingleTwinJoin.lean).
The rule and the additional terminal case differ. A certificate
`Peak x p E D n` sends an activation of x on D to an activation of p
on E, adding n steps and satisfying |E| = |D|+1. It has five rules.

1. Reverse a head step on p.
2. K x drops the first operand.
3. U x on v,z,E′ uses a gain-one pass by v on x z with R(z)
   pushed onto E′. If this returns D′ the output is z,D′.
4. U a b on z,E′ uses a gain-one pass by b on a z with R(z)
   pushed onto E′. If this returns D′, continue by a certificate
   from a on z,D′ to x on D.
5. A certificate to R(x) may be followed by a neutral walk to x.

K and U contractions add one each. Sequential costs add. These rules
give the length and activation assertions by induction and force p to
be guarded. A certificate need not exhibit x as a subtree of the
original p. A contraction can create it.

An **encounter** is a neutral walk into y followed immediately by
a certificate from that y and a continuing activation. Its cost is
the walk plus the certificate. Suppose no encounter costs less than
N and no event costs less than N. Then the following hold up to N.

- Every activated gain-one pass by p on x gives a certificate from
  p x to x.
- If a certificate from p to v starts with z pushed, and it is followed
  by a certificate from v to x and an activation, there is a certificate
  from p z to x with the sum of the two costs. Remove the push from
  its initial stack.

Prove both by induction on the cost. For the second assertion the
first three rules give a step on the left, a K contraction or rule 4.
In rule 4, first join inside a to certify a z. Certify the actual
receiver pass on a z, then join again with R(z) pushed. Undo the U
step. Every recursive use was cheaper. Rule 5 would give a cheaper
encounter, since the preceding certificate costs at least one. For
the first assertion inspect a pass. The inner U case has two maximal
passes, so use the second assertion with R(x) pushed. The terminal
case requires a maximal prefix and a neutral walk, exactly rule 5
after certifying the prefix. Bare K and U give rules 2 and 3.

Now take a least event of cost N. If there is a cheaper encounter,
choose a least one. Its guarded term and the lemma give Junction.
If there is none, the earlier [descent](second.md) cannot use a
nonempty chain. Its first maximal pass would give a certificate and
a cheaper encounter, using the rest of the chain for activation.
The remaining alternative is Flat with the direct neutral walk on
the square. In both cases the pass from w to q itself has a maximal
certificate. See [Peak](../../formal/FrontierResearch/SingleLinked1215Peak.lean). In Lean these
descents are given constructively as exclusion implications.

## 3. Applying a certificate to a blocked operand

Fix y. A wall means [Wall(y)](second.md). The name refers to a
syntactic certificate. A wall need not be dead in isolation. Only
a **positive step** of q to a wall implies a loop, impossible here.
In particular q and w are themselves walls.

**Erasure lemma.** Suppose a certificate from p to x starts with a
wall z pushed. Require activation of x and the same cost restrictions
as in section 2. Then either p z is a wall, or both of these hold.

1. p z folds to x. A fold uses head steps, neutral walks from R(v)
   to v and concatenation, with matching lists. Its cost equals that
   of the certificate. If x is a wall then p z is a wall.
2. No variant p′ obtained by replacing any wall subterms by arbitrary
   terms, or by changing discarded arguments in K redexes, can pass
   its next operand. Also close the relation under application and
   under taking one head predecessor on each side. No budget or activation is required of this
   hypothetical pass.

For the fold, induct on certificate cost. A head step is immediate.
K x applied to z returns x. U x applied to z gives a wall in the
receiver slot. In rule 4 put d = a z. The maximal receiver pass gives
a certificate on b d starting with R(z), another wall. Apply induction
to that certificate and to a starting with z. This gives consecutive
folds from b d R(z) to d and from d to x, unless a wall propagates
back. In rule 5 append the neutral walk, which costs strictly more
than zero. See [Press](../../formal/FrontierResearch/SingleLinked1215Press.lean).

For erasure use the same induction. A head step on p has a matching
one on p′ unless the original head was already blocked. At a replaced
K redex both sides discard their second slot. At paired
predecessors the two given steps match by determinism. At a primitive head
preserve its literal constructor or propagate the wall from the
operator. In rule 4 we know b d R(z) and d are outside the wall by
the first assertion. Write p′ = U a′ b′. An inner passage on any
v would require a passage by a′ on v, excluded by induction on a.
A terminal one would require a passage by b′ (a′ v) on R(v).
This is excluded by induction on b d because z can be changed to v.
This argument is why uniformity in the replacements matters.
The K, U and neutral cases follow as for the fold. See
[Erase](../../formal/FrontierResearch/SingleLinked1215Erase.lean).

## 4. When the receiver does not gain one

We need a strengthening of the loop test for Flat. Assign every wall
grade zero. Work in the natural numbers. K u and U u have grade d+1
if u has grade d. Two children of grade d+1 give an application of
grade d. Grade zero permits any extra operand. Allow head predecessors
and increasing a grade.

A positive step from q to a term of grade zero is impossible when q
is live. Here are the details. First the grade is preserved when
replacing copies of y by fall terms as in the [loop lemma](second.md).
A replacement which interrupts a head step already gives a wall.
Next a head step preserves the grade or the source is a wall. Invert
the rules at K and U. Unless already blocked, K a or U a of grade d
has d positive and a of grade d−1. U a b of grade d gives a at d
and b at d+1. For an internal U contraction at grade d the inputs
a,b,z therefore have grades d+1,d+2,d+1 and b (a z) R(z) has grade d.
If instead U a b has grade zero with arbitrary z, then a z has grade
zero, b has grade one, and b (a z) has grade zero. It may receive
R(z) regardless of its grade. K and steps in the operator follow by
the same inversion. This is where the lower bound zero matters.

If there were a successful packed computation from grade zero,
choose a shortest one. A bare X of grade zero would already be a
wall. Otherwise a step either shortens the run at grade zero or we
are at a wall. In a wall descend through its certificate. Extra
operands move onto the stack. An applied K or U wrapper or a reverse
step consumes a contraction, leaving grade zero. An unapplied wrapper
cannot reach X. At a fall term use the hypothesized positive first
step of q with the replacement just proved, again giving a shorter
run at grade zero. This contradicts minimality. In particular if q
were live it could have been the original packed source.

Finally every activated nonnegative passage by p on v gives p v
grade d+1 if v has grade d. Use induction on cost. In an inner U step
both passes are nonnegative, giving a v grade d+1, b (a v) grade d+2
and R(v) grade at most d. A terminal route needs a nonnegative prefix
on R(v). Bare K and U are the unary rules. Thus if b passes a y
nonnegatively, even grade zero for a y would give b (a y) w grade
zero. See [Fence](../../formal/FrontierResearch/SingleLinked1215Fence.lean).

**Unary conclusion.** Suppose p gains one on y, μ(p y) ≤ μ(w), w
is live, and no first step of p y gives grade zero. Assume no earlier
event or encounter as above. Then p y reaches K y or U y. Indeed
the clock excludes a terminal. In an inner step both passes are
maximal. The erasure lemma folds b (a y) w to a y. The latter already
has a maximal certificate ending at y. A last neutral walk in the fold
would therefore give a cheaper encounter. More precisely, in a
concatenation first convert the last fold into head steps, placing
those steps before the certificate, and then handle the first fold.
The initial U step leaves strict room in the budget. The earlier
clock and the grade-zero exclusion descend to a y. Induct to bare
K or U. See [Unary](../../formal/FrontierResearch/SingleLinked1215Unary.lean).

## 5. Comparing the two passages

For Junction, first suppose q enters its left y. Its activation
continues by a maximal certificate on y with y pushed. On stripping
steps and any final neutral lifts in the certificate, at each binary
U the receiver must be maximal and the first component continues
with y pushed. The discarded lifts become part of the activation.

For a right exit the current p has a guarded first spine, the pass
by p on y loses one, and it leads into the original maximal
certificate on y. Initially p = y. Maintain μ(p y) ≤ μ(w).
A terminal route with nonnegative prefix contradicts this clock.
A negative prefix would leave a neutral walk into y giving a
cheaper encounter. On an inner route write the two gains as
g for b and h for a. Then g+h=0. If h=1, the guarded first
component forces a shorter neutral walk into y, again a cheaper
encounter. If h=0 then g=0, so the clock descends to a and C085
would make it unguarded. Thus g=1 and h=−1. The transmitted clock
and the same continuation permit repetition. The guard used here
comes from the first slot of rule 4, even if the receiver also has
a guard. See [Side](../../formal/FrontierResearch/SingleLinked1215Side.lean).

Follow this computation alongside the gain-one passage on q. Each
inner choice on q has both subpasses maximal. The common spine must
reach a terminal on q because it is guarded. At each level, the
absence of a wall after the first step descends by the fold in
section 3. At the terminal, b (a q) must pass R(q) maximally and
the erasure lemma on b (a y) gives Switch. This proves
[priceQ](../../formal/FrontierResearch/SingleLinked1215Compare.lean). At y = U (K x) b the only
possible comparison is at the root, where changing (K x) y to
(K x) q is a permitted replacement. This proves the exclusion.

For Flat keep the current p live. This is initially true by activation
of y. At every inner choice on q the two maximal passes imply b
cannot be live. Otherwise the [earlier descent](second.md) on that b
would force a cheaper encounter. A nonempty chain gives one at its
first link, and a direct neutral walk would enter the maximal
certificate on a q. Thus a is live. The zero-gain pass on y takes
the inner route by its clock. It must preserve gain zero on the
live a. A gain of one there would require an earlier encounter or a
direct neutral walk with strict delay contradicting the transmitted
clock. This establishes the induction and excludes bare K or U.
At the terminal on q, either b passes a y maximally, giving Switch,
or a passes y maximally. In the latter case a cannot be live by the
same delay argument, hence b is live. Section 4 gives the unary
conclusion. This proves [priceFlat](../../formal/FrontierResearch/SingleLinked1215Flat.lean).

An independent timing test and its equality case are in the
[clock note](clock.md). The open issue is whether either comparison
can actually occur **with** the original passage, the shifted walk
and their shared continuation. A pair of unrelated tests of b does
not suffice.
