# A rank bound for the full computation

15 December 2026 · [question and notation](README.md) · [route](rank-route.md)
· [C085](../../research/claims/C085.md).

This note rules out some inputs to a shortest successful pair. It also
gives a counterexample to extending a bound on the input to the operator.
The existence of the pair itself is open.

## Two different minima

Here we minimize **i+j+m**, including the final activation of cost m.
In the [earlier reductions](second.md) we minimized only i+j.
We do not assume the same witnesses minimize both.

Write Full(N) when there are passes through t on Q(t) from E to S,
then through t on t from S to D, an activation of t on D, positive
total gain and i+j+m < N. We impose no further conditions. In
particular an individual pass might at first seem to lose.

**Lemma 1.** If Full(N) fails, every pass with a continuing activation
of total cost at most N gains at most one. Every terminal walk in R(x)
with such a continuation of total cost *strictly below* N gains at most
zero. A witness minimizing i+j+m satisfies the individual gain bounds, the clock
comparison and the spine condition of C085.

**Proof.** Use the induction of [C085](../../formal/FrontierResearch/SingleRightEvent.lean)
on the sum of the pass and activation costs. The remaining suffix is
always included. Stripping a head step or a U contraction saves at least
one, even on the first subpass of the inner route. Inside R(x), a left
choice loses one. The middle choice gains at most one then loses one.
A positive gain via the rightmost choice would directly give Full(N).
The same K, U, inner and terminal inequalities as in C085 now apply
with this clock. In a first positive pair, both individual gains are
therefore at most one and neither can be negative. The first pass
gives μ(R(t)) ≥ μ(Q(t)), and the second has the C085 spine by its
nonnegative gain and this comparison. As in the earlier note, μ is
paper notation. Lean proves a witness transformation, sending every
activation of R(t) to one of Q(t) with no greater cost. ∎

See [SingleLinked1215Full](../../formal/FrontierResearch/SingleLinked1215Full.lean), in particular
`fullWalk`, `fullBound`, `fastest`, `fromFast` and `fullClosed`.
The latter implication still has an open premise.

## Ranks

A term can have many ranks, or none. A certificate for rank d is a
finite derivation using the following rules on integers.

- X has rank zero. F has every rank.
- K p and U p have rank d+1 if p has rank d.
- An application of two terms of rank d+1 has rank d.
- A predecessor of a head step inherits the rank of its result.
- A rank may be increased.

Throughout, having rank d means admitting a certificate at d. We make
no claim of minimality.

For instance Q(p) and R(p) both have rank d−1 if p has rank d.
The unary K and U rules are distinct from the application rule.
Neither bare K nor bare U has a rank.

**Proposition 2.** Suppose Full(N) fails.

1. If x has rank d and activates from its own syntax on a list D at
   cost at most N, then |D| ≤ d. The supplied terms in D are arbitrary.
2. Suppose p passes x from E to D with |D| ≤ |E|, followed by that
   activation, at total cost at most N. Then p x has rank d+1.
   If p is live, p x has rank d. In particular a live operator cannot
   gain one on an input activated at its rank bound.

**Proof of 1.** Ranks are preserved by head contraction. To invert a
rank derivation, remove any final increases. If the derivation comes
from a step, determinism identifies its result. Otherwise inspect the
last constructor. K a b of rank d gives a of rank d. In U a b z of
rank d, a and z have rank d+1 and b has rank d+2. Thus b (a z) R(z)
has rank d. A step inside the operator uses the same argument
inductively.

Induct on activation cost. A head step reduces the cost. A neutral
head (an inert name with zero or more arguments) can activate only
as bare X on the empty list. At K a one supplied operand is lost and
a has rank d−1. At U a the list begins y,z. The passage through y on
a z starts with R(z) and the remaining list. It gains at most one
by Lemma 1. The activation of a therefore has at least |D|−1 operands,
including z, and a has rank d−1. Finally U a b gives a rank d and b
rank d+1. An activation from the operator U a is covered by its
preceding case with b pushed. An activation from b uses the first
supplied z and receives a z and R(z), increasing the list length
by one. This proves the bound. No rank on an external y or z was used.

**Proof of 2.** Induct on the pass cost with the total cost bound.
Stripping steps preserves the claim. Bare K and U are dead and give
the unary rules. A one-argument U would lose one. For U a b on the
inner route, the two subpasses are nonnegative by Lemma 1, since
pushing R(x) costs one. Thus a x has rank d+1 and b (a x) rank d+2.
After application to R(x) this gives d+1. If the original operator
is live at least one of a,b is live, saving one rank in this argument.
On the terminal route the receiving pass on R(x) is nonnegative,
since the terminal walk cannot gain. Rank d−1 on R(x) therefore gives
rank d on the result. Step backwards through the initial U contraction.
The last assertion follows from part 1 on p x. ∎

Part 2 in fact works with *any* starting family of ranked leaves.
Part 1 uses the inert names specifically. See
[SingleLinked1215Rank](../../formal/FrontierResearch/SingleLinked1215Rank.lean), especially
`transfer`, `preserveRank`, `capacity`, `fullLoad` and `oneBarrier`.
The bounds are attained by K X on [F] and U (K X) on [K,F].
The latter receives K as an external operand, which has no rank.
R(X) has rank −1 and no activation.

**Corollary 3.** In a pair minimizing i+j+m, for every integer d
such that t has rank d, we have d ≥ |E|+1 and hence d ≥ |D|+2.
Every rank of Q(t) is at least |E|.

Indeed R(t) activates on E, so use its rank d−1. For the square,
the first pass has live operator t and is nonnegative, so its input
rank transfers without increase to R(t). These are `reserveRank`,
`spare` and `noSplit`. The statement allows terms with no rank.
In particular it does not amount to assigning an integer to every
closed program.

## A live operator can nevertheless gain one

The input qualification in Proposition 2 matters. Here is a live
operator P of rank two that gains one on a different live term s.
Write [n]v for n K wrappers and W(a,b) for U a b. Take the
[existing seed](../2026-12-14-single-event.py) s with name X.
The following is a literal specification.

    G = W(K,[1]K)       I = W(K,G)       V = W(I,G)
    B = W(U ([2]K), W(U ([18]K), W(U ([2]K), U ([2]K))))
    T = W(B, U ([3]X))
    s = W(K, W(V,T))
    Z = K W(U F, W(K (U F), U (U F)))
    C = [2]X
    P = W(U (K Z), U C)

P (K K) reaches X, and s ([7]K) reaches X. Z has every rank,
so the displayed syntax gives rank two to P. Four short head
calculations, including these two, are certified by evaluating
[SingleMachine](../../formal/FrontierResearch/SingleMachine.lean)
in the Lean kernel. The remaining two are

    T (V (K s)) →* K,     s Z →* K K.

The first implies that s passes any z reducing to s with no change
of stack. In fact s z reduces to T (V (K z)) R(K z) R(z). The head
test returns K, and R(K z) returns the indicated z. To justify
preparing z inside a test for K, decompose a preparation of an
application into a head path to an application and preparations of
its children. Each subsequent head step can be expanded to a path
preserving preparation. In particular a preparation to bare K is
itself a head path. This is `expandStep` and `expandK`.
Consequently Q(s), R(s) and R(R(s)) return s. The two triples
admit walks selecting the rightmost copy with unchanged operand lists.

For w=C R(s), the relevant prefix of P s is

    P s → (U C) (U (K Z) s) R(s)
        → (U (K Z) s) w R(R(s))
        → s ((K Z) w) R(w) R(R(s))
        →* K R(R(s)).

Here s ((K Z) w) R(w) reaches K by the second test above. Therefore
P passes s from F followed by any list to that list, by the two
unchanged walks. Choose the remaining list [[7]K] for the final
activation. The proof in
[SingleLinked1215Probe](../../formal/FrontierResearch/SingleLinked1215Probe.lean) uses `seedPass`,
`reward`, `sendPass` and `liveMaximum` to check the origin as well as
the result. This is a counterexample to bounding gain by a rank on
the operator alone. It does **not** give the two linked passes.
In fact Q(s) returns s, excluding positive linked gain at s on all
stacks by the [return obstruction](README.md).

The open problem is to control terms without a sufficiently low
rank, or to construct two linked passages of positive total gain with their
actual common term and intermediate list. A witness for that open
question would still need a separate closed β argument.
