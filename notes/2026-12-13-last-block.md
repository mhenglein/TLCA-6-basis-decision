# Replacing every last argument by the same tree

13 December 2026. [Issue 74](https://github.com/mhenglein/TLCA-6-basis-decision/issues/74). [Lean source](../formal/FrontierResearch/LastBlock.lean). Closed β target. The rules are K and one ternary proper rule. This is a partial answer to [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69).

## The exact replacement law

Take any body C on t,b,x and a nonempty application tree R on x alone. Replace every x in C by R simultaneously, leaving all other leaves alone. Call the result C[R]. Then

    {K, λt b x.C[R]} is a basis
      iff R is a single leaf and {K, λt b x.C} is a basis.

This is [LastBlock.exact_graft](../formal/FrontierResearch/LastBlock.lean#L81). The quantifier on C allows erasure and any multiplicities. It does not give a test for arbitrary C when R is a leaf.

### Why a fork fails

If C[R] gave a basis then some earlier terms A,B without x would make C[R] give f (g x) on fresh f,g,x. This follows from the [first rule that consumes the final operand](../formal/FrontierResearch/Consume.lean#L236) since K discards it. Write D for C with A,B installed. No assumption about the structure or termination of A,B is needed.

For a fork, R has head x and a nonzero number j of operands. Let V be the term with j unused leading binders and body R[x]. Its free x stays free. Then R[V] reduces to R[x], since V drops all j operands. Substituting V for x in D[R[x]] gives

    f (g V) =β D[R[V]] =β D[R[x]] =β f (g x).

Confluence cancels f and g, giving V =β x. A reduct of V still has a leading binder, whereas x is normal. This proves the contradiction. The auxiliary lambda V is a substitution in the proof. It never becomes an extra primitive or a proposed basis expression. For a leaf the replacement is the identity.

## A total test on an infinite family

Choose A,B as t,b in either order. Let P and Q be arbitrary finite lists of trees over x alone, including empty lists. Form

    C = A P₁ … Pₘ x (B Q₁ … Qₙ x).

Both t and b occur exactly once. For any two earlier trees f and g on the proposed input, instantiate A with m copies of K nested on f, and B with n copies nested on g. The extra arguments disappear. Conversion under the last binder gives λx.f x (g x). [RankOpen.enough](../formal/FrontierResearch/RankOpen.lean#L46) now gives full closed abstraction. In the swapped case supply the argument for B first.

Given P,Q, the order and R, return yes exactly when R is a leaf. [LastBlock.classification](../formal/FrontierResearch/LastBlock.lean#L155) proves the test for C[R]. This replaces **all** occurrences, including those in P and Q. The [positive and negative controls](../formal/FrontierResearch/LastBlock.lean#L159) include b x (t x) and t (x x) (b (x x)). They use the same K.

There is no enumeration bound in the proof. Only the structured family has a test here. To recognize the family directly from a raw body one may try the finitely many subtrees for R, then match the two spines and their padding. In any match the last argument of the second spine is exactly R, so conflicting answers cannot arise.

## Verification and limits

The initial Lean check needed explicit context indices for the two substitutions and the last variable. Adding those annotations changed no statement. Build with Lean 4.33.1 and run `python3.12 scripts/check_formal.py` from the root. The exact audit includes all thirteen lemmas of this module. The unrestricted single-repeat problem remains open. In particular this proof does not say that two different, overlapping or differently placed uses of x can be replaced by one block.
