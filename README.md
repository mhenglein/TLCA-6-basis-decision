# TLCA 6. Can we recognize a combinator basis?

**A [candidate proof of undecidability](notes/2026-12-13-interpreter.md) is under review.** It uses thirteen proper rules and a program that reverses a supposed decider at its own index. See the [first independent readings](reviews/2026-12-13-interpreter.md). The new steps are being formalized. The following earlier results have already passed kernel replay.

**The proper basis problem is NP-hard under closed β-conversion**, even with I,K,T and one additional rule. The [four-page proof](output/pdf/lower-bound.pdf) turns an exact-one selection problem into four explicit proper combinators. [Lean checks the reduction in both directions](formal/FrontierResearch/Encoding.lean#L150), including [the exact number of leaves](formal/FrontierResearch/Encoding.lean#L246). The starting NP-completeness result and the polynomial-time writing argument remain outside Lean. See the [independent reviews](reviews/2026-12-13-encoding.md).

The [classical S,K criterion](formal/FrontierResearch.lean#L177) gives a search that eventually finds witnesses on every complete input. The search alone has no stopping rule for arbitrary incomplete inputs.

[Two-target paper](output/pdf/two-targets.pdf) · [Lean proof](formal/FrontierResearch.lean) · [Problem](research/problem.md) · [Sources](sources/README.md) · [Review](reviews/2026-12-13-witness.md)

Lean also proves that [identity alone fails and a selector is necessary](research/claims/C004.md).

The [next reduction](notes/2026-12-13-two-open.md) leaves two searches after checking for a selector, an omitted argument and a copied argument. Can we construct expressions P and Q such that P x reduces to x a and Q x reduces to f (g x)? The names a, f and g are available to the respective expressions, but x is supplied only at the end.

For [nested equations with one positive arity per operation](research/claims/C018.md), solvability is NP-complete. Each function can also be passed as a value. The [proof](notes/2026-12-13-bare.md) constructs corresponding proper inputs. For `F a` and `F a b` together, [a further procedure](research/claims/C019.md) tests for solutions where the shorter call still lacks the input that F selects. [Fixed erasers and projections](research/claims/C020.md) allow a different extension that counts exactly how many arguments reach each K z.

The [six-row counterexample](notes/2026-12-13-payload.md) shows why the [checking rule](research/claims/C022.md) needs actual expressions over the chosen input. All six equations have a common lambda solution. But their unmarked checking input is incomplete even with extra helpers of the permitted kinds.

A [finite table procedure](research/claims/C012.md) decides one restricted class. The [direct chain replay](experiments/records/E004.md) checks composition for p p q p q. A [limit on finite identity tests](research/claims/C015.md) explains why the same approach cannot force the exact flip. These are partial results.

## Verify

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed. Run `python3.12 scripts/check.py --experiments` for the [eight experiments](experiments/manifest.json). See the [fresh replay of 193 theorems and eight experiments](results/encoding.json). Build the lower bound with `tectonic --outdir output/pdf paper/lower-bound.tex` and the criterion with `tectonic --outdir output/pdf paper/two-targets.tex`.

[State](STATE.md) · [Index](research/INDEX.md) · [Plan](research/PLAN.md) · [Contributing](CONTRIBUTING.md)
