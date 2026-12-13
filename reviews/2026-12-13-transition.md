# Review of fixed-arity equations and the flip counterexample

13 December 2026. Two independent internal read-only Codex reviews. Ordinary mathematics. The Python replay checks particular finite examples. There are no new Lean declarations in this change.

## Fixed arities

The first reader checked [44b10d8](https://github.com/mhenglein/TLCA-6-basis-decision/tree/44b10d8b34eef5882dc3aebebe5bf07576bd5a10) for [issue 20](https://github.com/mhenglein/TLCA-6-basis-decision/issues/20) and [issue 21](https://github.com/mhenglein/TLCA-6-basis-decision/issues/21). The reader reconstructed both directions of the decision procedure. In particular the composition used for each new pair defines one operation at every occurrence. For the reverse direction a continuation only needs to mention definitions made later in the history. The reader accepted the decreasing node count and the polynomial certificate, and found no counterexample for fixed arities. The reader requested five clarifications.

[The revised proof](https://github.com/mhenglein/TLCA-6-basis-decision/commit/77aa28e325518ebc05cc3d16611a3e93467a1e7d) addresses those points.

1. Tag each distinct receiving symbol once. Repeated occurrences must share its tag.
2. On distinct fresh a,b, trace the projection test with a and b both replaced by z. The bare result forces one fixed choice without residual arguments. The final wording points directly to the general trace lemma, which allows a non-injective substitution.
3. At first consumption the external variable must be the last supplied argument. The apparent exception A g w f reduces to f (g w) but has f after w. No helper can use that pattern at the first consumption of w.
4. The original review suggested the empty input could use I,K,T alone. They fail composition. The translated list always contains the identity test, even when the original list is empty. Supplying I to J reveals S. The reader accepted this correction.
5. The identity marker is itself passed as a value. Prove its β-equality to I by a root contraction and reduction under a renamed binder. The final wording uses a separate fresh binder following the reader's suggestion.

The reader rechecked the changes at 77aa28e and had no remaining mathematical objection. The reader also checked the marked K and S calculations, the mixed-arity dispatcher and the Python code at 44b10d8. In the failed first attempt, c = I made both K K c and T K c return K. Taking c = K (K I) separates these cases. The [clean checkout receipt](../results/ranked.json) records all five experiments at 44b10d8. Their source did not change in the subsequent proof edits.

## Guarding the flip

A separate reader checked [b6b1b22](https://github.com/mhenglein/TLCA-6-basis-decision/commit/b6b1b22182ea78cec09ef936967e0ede37ebfec2) for [issue 22](https://github.com/mhenglein/TLCA-6-basis-decision/issues/22). The reader verified that the test y p = y is impossible for any closed p, checked both displayed bypasses and recovered completeness from C003. The induction using Dₙ discards every earlier argument even when a discarded tree contains the same p or x. It relies on the last argument being a whole earlier parameter. No objection remains for that statement.

## Scope

These results do not decide arbitrary proper inputs. The explicit identity equations have one arity for each operation. The translation to finite bases may expand the written tree exponentially. A test that puts a bare operation into another call and also supplies it with an argument already falls outside the proof. The obstruction for the flip rules out one proposed remedy.
