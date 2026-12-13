# TLCA 6. Can we recognize a combinator basis?

**The problem is NP-hard under closed β-conversion**, even with I,K,T and one further proper rule. The [four-page proof](output/pdf/lower-bound.pdf) reduces a selection problem to shared identity equations. Lean checks [both directions for the equations](research/claims/C010.md). Lean also checks [extraction of every instantiated test](research/claims/C013.md). The [whole-rule argument](research/claims/C009.md) remains an ordinary proof. See the [review](reviews/2026-12-13-guards.md).

The full decision question remains open here. A finite set is complete exactly when it represents S and K. Lean checks this classical criterion.

[Two-target paper](output/pdf/two-targets.pdf) · [Lean proof](formal/FrontierResearch.lean) · [Problem](research/problem.md) · [Sources](sources/README.md) · [Review](reviews/2026-12-13-witness.md)

Lean also proves that [identity alone fails and a selector is necessary](research/claims/C004.md).

The [next reduction](notes/2026-12-13-two-open.md) leaves two searches after checking for a selector, an omitted argument and a copied argument. Can we construct expressions P and Q such that P x reduces to x a and Q x reduces to f (g x)? The names a, f and g are available to the respective expressions, but x is supplied only at the end.

For [nested equations with one positive arity per operation](research/claims/C018.md), solvability is NP-complete. Each function can also be passed as a value. The [proof](notes/2026-12-13-bare.md) constructs corresponding proper inputs. For `F a` and `F a b` together, [a further procedure](research/claims/C019.md) tests for solutions where the shorter call still lacks the input that F selects. [Fixed erasers and projections](research/claims/C020.md) allow a different extension that counts exactly how many arguments reach each K z.

A [finite table procedure](research/claims/C012.md) decides one restricted class. The [direct chain replay](experiments/records/E004.md) checks composition for p p q p q. A [limit on finite identity tests](research/claims/C015.md) explains why the same approach cannot force the exact flip. These are partial results.

## Verify

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed. See the [133-theorem replay](results/tables.json). Run `python3.12 scripts/check.py --experiments` for the [eight experiments](experiments/manifest.json). See the [fresh replay](results/delays.json). Build the lower bound with `tectonic --outdir output/pdf paper/lower-bound.tex` and the criterion with `tectonic --outdir output/pdf paper/two-targets.tex`.

[State](STATE.md) · [Index](research/INDEX.md) · [Plan](research/PLAN.md) · [Contributing](CONTRIBUTING.md)
