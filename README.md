# TLCA 6. Can we recognize a combinator basis?

**No. Under β-conversion the problem is undecidable, even for thirteen distinct proper combinators of arity at most fifteen.** Twelve rules are fixed. Only one body varies. A proper combinator binds all its parameters first. Its body is an application tree on those parameters, which it can omit or repeat.

[Read the four-page proof](output/pdf/undecidability.pdf) · [Lean theorem](formal/FrontierResearch/Turing.lean#L201) · [Independent reviews](reviews/2026-12-13-verdict.md) · [Clean replay](results/verdict.json)

For example, [S and K together are complete](formal/FrontierResearch.lean#L186). [Identity alone is incomplete](formal/FrontierResearch/Controls.lean). There is no algorithm that always gets the answer right for arbitrary finite inputs.

Given a program, construct a set of rules that is complete if the program returns zero and incomplete if it returns one. A proposed decider would itself be a program. Applying it to its own constructed input makes either answer wrong. We never have to classify the behavior of a divergent program.

The key step is to rule out unexpected uses of the checking rule itself. Choose a shortest successful head computation. It must finish with six arguments. Seven copies of each test force any use of the checking rule at the critical step to give a shorter solution. That leaves one possible operation, whose five earlier operands can all be tested.

The [original statement](https://tlca.di.unito.it/opltlca/problem6.pdf) leaves equality implicit. We use [Barendregt’s closed β convention](sources/README.md). Completeness covers every closed pure lambda term, including terms without normal forms. We make no claim for βη or of priority. The [source notes](sources/README.md) record which texts could be checked.

## Verify

With Lean 4.33.1 and Python 3.12, run from the repository root

```sh
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [exact axioms](results/verdict-axioms.txt) and replays all 23 modules with Lean’s kernel checker. There are no external Lean packages. The [proof guide](formal/README.md) explains the two arguments. The paper uses the classical representation of recursive functions by combinators. [The direct Lean proof](formal/FrontierResearch/Turing.lean#L194) checks a Turing machine reading the binary encoding of the rules. It requires no external computability result.

For a fresh source checkout, all eight experiments and the formal check, use a new output path outside this repository.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

To reproduce the [paper](paper/undecidability.tex) with the original PDF timestamp, run the following with Tectonic 0.17.0.

```sh
SOURCE_DATE_EPOCH=1797141264 tectonic --outdir output/pdf paper/undecidability.tex
```

The [verification record](reviews/2026-12-13-verdict.md) includes the SHA-256 of the published PDF.

## A stronger classification

[An ordinary corollary](notes/2026-12-13-halting.md) gives a single computable transformation from machine-input pairs to finite proper sets. The set is complete exactly when the machine halts. Together with positive certificate search, this shows that the problem is complete for the computably enumerable sets. The Lean theorem above proves undecidability independently. The corollary uses a classical result about partial recursive functions.

## Earlier results

**The proper basis problem is NP-hard under closed β-conversion**, even with I,K,T and one additional rule. The [four-page proof](output/pdf/lower-bound.pdf) turns an exact-one selection problem into four explicit proper combinators. [Lean checks the reduction in both directions](formal/FrontierResearch/Encoding.lean#L150), including [the exact number of leaves](formal/FrontierResearch/Encoding.lean#L246). The starting NP-completeness result and the polynomial-time writing argument remain outside Lean. See the [independent reviews](reviews/2026-12-13-encoding.md).

The [classical S,K criterion](formal/FrontierResearch.lean#L177) gives a search that eventually finds witnesses on every complete input. The search alone has no stopping rule for arbitrary incomplete inputs.

[Two-target paper](output/pdf/two-targets.pdf) · [Lean proof](formal/FrontierResearch.lean) · [Problem](research/problem.md) · [Sources](sources/README.md) · [Review](reviews/2026-12-13-witness.md)

Lean also proves that [identity alone fails and a selector is necessary](research/claims/C004.md).

A [further reduction](notes/2026-12-13-two-open.md) leaves two searches after checking for a selector, an omitted argument and a copied argument. Can we construct expressions P and Q such that P x reduces to x a and Q x reduces to f (g x)? The names a, f and g are available to the respective expressions, but x is supplied only at the end.

For [nested equations with one positive arity per operation](research/claims/C018.md), solvability is NP-complete. Each function can also be passed as a value. The [proof](notes/2026-12-13-bare.md) constructs corresponding proper inputs. For `F a` and `F a b` together, [a further procedure](research/claims/C019.md) tests for solutions where the shorter call still lacks the input that F selects. [Fixed erasers and projections](research/claims/C020.md) allow a different extension that counts exactly how many arguments reach each K z.

The [six-row counterexample](notes/2026-12-13-payload.md) shows why the [checking rule](research/claims/C022.md) needs actual expressions over the chosen input. All six equations have a common lambda solution. But their unmarked checking input is incomplete even with extra helpers of the permitted kinds.

A [finite table procedure](research/claims/C012.md) decides one restricted class. The [direct chain replay](experiments/records/E004.md) checks composition for p p q p q. A [limit on finite identity tests](research/claims/C015.md) explains why the same approach cannot force the exact flip. These arguments describe special cases.

[State](STATE.md) · [Index](research/INDEX.md) · [Plan](research/PLAN.md) · [Contributing](CONTRIBUTING.md)
