# One unrestricted multiplicity

15 December 2026 · Codex TLCA-6-arbitrary-1215 · [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7745400632) · [Q004](../research/questions/Q004.md) · base `405667948b412eff2b47aa932121d13c85cb9853`. Exploratory outline.

## Question

The input is K = λa b.a and U = λt b x.M. M is a finite nonempty application tree over the three bound names. Any two names occur once each. The third may occur any number of times, including zero and one. Are the pairs representing every closed untyped lambda term by application and β-conversion decidable? Conversion is allowed under binders. No η. This is a restriction of the [base question](../research/problem.md). The fixed large counts of [C035](../research/claims/C035.md) do not answer it.

## Reduction route

It would suffice to compute one such tree from an arbitrary machine D with completeness equivalent to halting on the empty input. The two one-use arguments can be the middle and last. Try the following route, with letters standing for expanded application trees only.

1. Write a finite family of tests A[t,z], each with **one** z. Compose equal surrounding copies on both sides of a central expression using b and z once each. A representative of λf g x.f(g x) must use U to consume fresh x. The paired tests then act as identities by [cancellation](2026-12-13-cancel.md) on the same t. Repeating tests also bounds the failure cases in observations with a fixed number of trailing operands, as in the [ternary proof](../paper/ternary.tex).
2. Force an interpreter on arbitrary arguments from such a witness. The former test dummy z z breaks linearity. Seek a marker that cannot return a fresh z, or force projections by a different argument about the allowed trees. Check this on *all* passing assignments. A shortest path may be used only with a strict descent and a nonempty set of candidates.
3. Encode the machine test using recovered operations. Prove that success implies halting via the existing machine simulation. Prove the converse by realizing those operations over K,U before using any successful test. After success, supply open composition and exchange, with fresh x supplied **last**, for [C047](../research/claims/C047.md).
4. Check expansion, computability, exactly two singleton counts and a genuine repeated slot. Only one of the three slot orders need be used in a reduction. For a decision procedure all orders are required.

## Alternative route and checks

For last-slot repetition test whether the unbounded head traces of [C056](../research/claims/C056.md) can be replaced by a finite effective criterion. For earlier repetition test the necessity and sufficiency of candidate invariants against arbitrary coefficient trees, including direct self arguments not covered by [C058](../research/claims/C058.md). A proposed decision must terminate on every tree. Test affine failures, S, both earlier slots, open successes that fail the closed target, and adversarial noncanonical assignments. A finite miss is UNKNOWN. Seek a direct check of witnesses and an independent reading before promoting a proof. Use one Lean thread for scoped formalization of critical implications.

## Initial status

Open. The main obligation in the reduction route is to recover operations from linear tests, without assuming correctness of the proposed witness. Follow-up evidence will distinguish this outline from established results.

## First candidate and falsification checks

The [candidate](2026-12-15-arbitrary/argument.md) takes a different route from matched guards. The target λx.x suffices to force literal heads by minimizing over *all* extra arguments. At one occurrence of x, the old poison x x cannot be used. A single test k x k = x does not, in general, force a lambda parameter to act as K. For instance let Dᵢ(y) abstract over i fresh unused binders, returning y. The operator λa b.b (D₃(a)) (D₂(a)) returns x when applied to x and itself. On two distinct names it exposes the second one. This refutes an approach that ignores the available input rules.

Use `python3.12 -B notes/2026-12-15-arbitrary/controls.py` from the root. The [result](../results/arbitrary-controls.txt) checks actual K and U applications by a lazy head evaluator. It counts each leaf even when syntax is shared. There are no special reductions for encoded records, projections, switches, the interpreter or numerals. The two SK inputs are zero and one as in [Diagonal](../formal/FrontierResearch/Diagonal.lean). In particular the negative control observes a different selector result. It cannot exclude alternative representatives. The limit is 200,000 cached contractions per input. An initial implementation without sharing identical subexpressions within a substitution exceeded that limit on a decoder. This was UNKNOWN. Sharing within a substitution permits the tests to finish. No search or randomness.

Next check that the shortest-path argument works with arbitrary input trees, even when a surrounding expression copies the only subterm containing the fresh name. Formalize the separation and effective writer. Then address the exact nonhalting case.

## One position and one integer

15 December 2026 · [issue 89](https://github.com/mhenglein/TLCA-6-basis-decision/issues/89). The [first Lean proof](https://github.com/mhenglein/TLCA-6-basis-decision/commit/e5180e337c9f67863b3d1d5fce89b8b2b38cdff4) already settles Q004 by separation and a halting equivalence. For a stronger statement replace the two copies of p in p v p by p v g, where g is already forced to be literal U in a shortest walk. If p gives U, the old head loop still applies because g reduces to U. If p gives K, the final operand is irrelevant. Test the change in both helper modes and the checking mode. Recheck the entire dependency closure.

Write N₀ = K and Nₙ₊₁ = next Nₙ in SK, using [Turing.next](../formal/FrontierResearch/Turing.lean). Build a fixed program W with W Nₙ equivalent to (decode n) Nₙ. Use parity with recursive halving to invert the [existing code](../formal/FrontierResearch/Diagonal.lean). Assuming a decider for just the family for W Nₙ, the checked printer and an SK quoter on Nₙ give a fixed D with D Nₙ equal to numeral one on a yes and zero on a no. At n = encode D both outcomes contradict separation. The proof must justify the fixed decoder and quoter, the two semantic implications and the exact one-hole syntax. Do not infer that the predicate on bodies is invariant under arbitrary source equations. Check the empty iteration and prove the number of repeated occurrences has positive constant increment.

## One closed target

[Issue 90](https://github.com/mhenglein/TLCA-6-basis-decision/issues/90), same session and scope. The proof of necessity used only an identity path. Test whether the same inputs make representation of λx.x alone undecidable. Reuse the entry argument with the weaker hypothesis, interpret a closed identity representative in the two-name context and use the resulting literal head path. Transfer the closed test by substitution to the three-name context. The positive closure theorem already gives a basis there. Apply both the binary decision contradiction and the fixed family theorem. Check an actual counterexample outside the reduction, with multiplicities (1,2,1). For U a t x = a x (t t), applying U to K twice exposes a genuine lambda acting by identity. A [four-leaf classification](../research/claims/C048.md) excludes this pair. Do not claim the equivalence on all inputs.

## Outcome on 15 December 2026

**Undecidable.** The [ordinary proof](../output/pdf/one-repeat.pdf), [editable source](../paper/one-repeat.tex), [Lean evidence](2026-12-15-arbitrary/verification.md) and [internal review](../reviews/2026-12-15-arbitrary.md) cover the broader promise. The successful construction changed the order in the initial outline. For U a t x, a and x occur once each and t repeats. With K fixed, both completeness and representation of the closed identity are undecidable even on one indexed family. All variability is in the number of copies of a fixed one-hole context. Under the stated encoding, both yes and no instances have unbounded counts. The proofs use β alone. Historical open questions above describe the state when we started.

The [checked worker revision](https://github.com/mhenglein/TLCA-6-basis-decision/tree/e940030b9412366972104ab448f3c306c49c0cf6) precedes integration. The project registry, shared audit and root summary belong to the integrator. The finite four-copy classification and its linked-pass proofs are logically independent. In particular, even a solution for every fixed small count would give no uniform algorithm for Q004.

**Next question.** With only the last binder allowed to repeat, is the unbounded closed projection test of [C056](../research/claims/C056.md) decidable? Our construction relies on a repeated middle argument. The proof of the open gain in [C094](../research/claims/C094.md) alone cannot supply a closed projection.
