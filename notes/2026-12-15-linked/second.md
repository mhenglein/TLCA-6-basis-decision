# Loops and neutral walks inside a first positive pair

15 December 2026. [Question and notation](README.md) · [C085](../../research/claims/C085.md)
· [loop route](loop-route.md) · [chain route](tower-route.md).
The two results below are necessary conditions. They leave open the existence
of a positive linked pair for U a b z → b (a z) (z (z z)).

## A finite proof of non-activation

Fix t. Write F for the smallest class containing Q(t) and closed under

    p ↦ p u     for arbitrary u,       p ↦ t p.

Equivalently, its elements start with t applied to either t or another
member of F, followed by any arguments. Let B be the least class containing F and closed under
adding arguments, wrapping p as K p or U a p for any a, and taking
predecessors of head steps. Every certificate in these inductively
defined classes is finite.

**Loop lemma.** If Q(t) makes one step into B, no member of B with
any list of supplied operands can activate bare X, even from those operands.

For example, Q(t) →* U a R(t) suffices. Here R(t) belongs to F.
The path has positive length because R(t) properly contains t.
The condition includes the ordinary loop Q(t) →⁺ Q(t), and also
allows arbitrarily many applications around the repeated terms.

**Proof.** Replace selected whole occurrences of t by members of F.
In a single occurrence of t this either leaves it alone or replaces
the whole thing, by strict decrease of size in a subtree. Thus the
replacement preserves F by induction on its construction. A head step
in the original term can be matched in the new one unless a replaced
subterm interrupts the operator spine. In that case the new term is
already in F, including all the pending operands. For a matched U step
replicate the replacement in each copy of the third operand. It follows
that replacement preserves B as well. In the K and U wrapping cases, a
replacement that cuts across the constructor again puts the new term in F.

Suppose some member of B with supplied arguments activates bare X.
Pack the operands into the term and choose a run minimizing the number
of contractions. Induct within that number on the B certificate. An
added argument moves to the supplied list. A reverse step in the
certificate or an applied K or U wrapper uses one contraction, leaving
a member of B with some operands. An unapplied wrapper cannot produce
bare X on the empty stack. In the F case write the term as t x with
further operands, where x is t or a member of F. The **first** step
of Q(t) still takes place at t x because only the argument changed.
Its result is the original result with replacements, hence lies in B.
This consumes a contraction and contradicts minimality. ∎

[SingleLinked1215Loop](../../formal/FrontierResearch/SingleLinked1215Loop.lean) proves `mixedStep`,
`start`, `spread`, `cycle`, `receiverLoop` and `blocked`. The distinction
between the two slots of U matters. With Q(t) only in the first slot,
U Q(t) (K (K X)) K reaches X in three steps (`wrongSlot`).
The live input t = U (K (K X)) U activates on [K K, K] in six steps
even though its square is excluded (`liveLoop`).

## A smaller neutral walk

A **neutral walk** enters one selected copy of y from R(y) without
changing the length of the operand list. A **chain** from y to x has
at least one link. At a link with term a z it enters the right child
z by a pass through a of gain exactly one. Require a to be dead, meaning
no stack can activate an X from inside a. All intermediate stacks match
as lists. The chain is therefore a sequence of visits to right children.
Its cost is the sum of the pass costs. We use minimum costs as
a mnemonic. In the argument below μ(p) > μ(q) denotes `Later p q`,
which sends **each** activation of p to an activation of q of strictly
lower cost on some stack. The sign ≥ denotes `After`, allowing equal
cost. Both comparisons hold vacuously when p is dead. We suppress
the fixed rule in this notation. When using the strict inequality below,
the left side is live. The `Later` comparison in `Direct` is a separate
hypothesis from the exhibited walk. It need not use that walk's stacks.

**Descent lemma.** In a first event of cost i+j with the notation
E → S → D of [C085](../../research/claims/C085.md), one of these
subcomputations is necessary.

1. If the second pass gains one, a neutral walk from R(y) to y followed
   by a chain to t ends on D. Their combined cost is strictly below j.
2. If the second pass gains zero, the first gains one. A neutral walk
   from R(y) to y followed by a chain to Q(t) ends on S, with combined
   cost strictly below i. Alternatively, the walk can end directly on
   Q(t), on S, at cost strictly below i. This last alternative requires
   μ(R(t)) > μ(R(Q(t))).

In each case the remaining activation is available on the indicated
stack. The starting stack of the walk is existential. Neutrality asserts
only equality of lengths. The term y must head-reduce to a two-argument
U and its square must escape the loop lemma.

**Proof.** Fix the minimum cost N = i+j. By
[C085's trace and inside lemmas](../../formal/FrontierResearch/SingleRightEvent.lean),
active passes of cost at most N gain at most one, and active walks in a
terminal triple of cost below N gain at most zero. An earlier event in
either lemma contradicts minimality. At nonnegative gain through p on
x the clock also gives μ(p x) ≥ μ(x).

Consider any gain-one pass through p on x of cost n ≤ N, followed
by activation of x on the exact final stack D′. Suppose the two
possible conclusions are excluded for this pass, namely a neutral
walk followed by a chain to x on D′ at cost below n, or a neutral walk
directly to x on D′ at cost below n with μ(p x) > μ(R(x)). We prove
that p is dead by induction on n.

- Forced head steps consume cost and propagate the strict clock
  comparison. Bare K and U are dead. A one-argument U loses one.
- For p = U a b, a terminal route goes through b (a x) on R(x).
  The prefix must gain one and the walk in R(x) must be neutral.
  Strip the initial U contraction from any activation. Apply the
  prefix clock to get a cheaper activation of R(x). This is μ(p x) > μ(R(x)),
  the excluded direct case.
- On an inner route b passes a x with R(x) pushed, then a passes x.
  Since pushing costs one, both passes must gain one. First apply
  induction to a. A shorter chain there would already work. A direct
  walk there would give μ(a x) > μ(R(x)), so μ(b (a x)) ≥ μ(a x)
  transfers that bound. After the initial contraction the activation
  comes from b (a x) or R(x). Either gives μ(p x) > μ(R(x)). Thus
  a is dead.
  Now apply induction to b. Either of its two alternatives can be
  extended by the actual pass through the now dead a on x. The
  resulting chain is nonempty and its cost, including the walk, is
  below n. Thus b too is dead. Together these imply p is dead.

Apply the result to the second pass if it gains one. Its operator t
is live. The direct case would give μ(Q(t)) > μ(R(t)), contrary to
the clock of C085. Otherwise apply it to the first pass, whose
continuation is the second pass and then activation. This proves
the alternatives. Finally, a neutral walk cannot go directly left.
The middle route requires a gain of one, and on the rightmost route
at least one pass has nonnegative gain. Its operator y is live from
the remaining computation. Stripping steps before a nonnegative pass
through a live operator leaves precisely a two-argument U. The walk
and continuation activate R(y), so the loop lemma cannot apply. ∎

[SingleLinked1215Tower](../../formal/FrontierResearch/SingleLinked1215Tower.lean) gives `powered`,
`dormant`, `neutralHead`, `narrower`, `noEvent` and `closed`. The proof uses
`neutralHead` as a separate restriction that can be applied to the walk
and its continuation. The main implication is constructive and stated
by exclusion in Lean. Ruling out all the
displayed alternatives for first events rules out a basis in
[closed β without η](../../research/problem.md). It does not follow
that a neutral walk or a chain constructs a first event, let alone a
basis. The seed in [the controls](../../results/linked-controls.txt)
has a neutral walk, but its square returns its input.

## Remaining problem

Can the neutral walk coexist with the recorded continuation and the
same linked pair? The argument does not classify what a dead operator
can do with its supplied arguments. In particular dead operators may
use live operands. Investigate which neutral walks can occur above
a chain of maximal passes with such operators.
