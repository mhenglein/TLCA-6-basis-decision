# TLCA 6. Can we recognize a combinator basis?

**Partial result under β-conversion.** A finite set of proper combinators is complete exactly when it can represent S and K. Lean checks this classical criterion. There is no general rejection algorithm or undecidability proof here.

[Two-page paper](output/pdf/two-targets.pdf) · [Lean proof](formal/FrontierResearch.lean) · [Problem](research/problem.md) · [Sources](sources/README.md) · [Review](reviews/2026-12-13-witness.md)

Lean also proves that [identity alone fails and a selector is necessary](research/claims/C004.md).

The [next reduction](notes/2026-12-13-two-open.md) leaves two searches after checking for a selector, an omitted argument and a copied argument. Can we construct expressions P and Q such that P x reduces to x a and Q x reduces to f (g x)? The names a, f and g are available to the respective expressions, but x is supplied only at the end.

## Verify

With Lean 4.33.1 and Python 3.12, run `python3.12 scripts/check_formal.py`. No external Lean packages are needed. See the [clean-source receipt](results/parallel.json). Build the paper with `tectonic --outdir output/pdf paper/two-targets.tex`.

[State](STATE.md) · [Index](research/INDEX.md) · [Plan](research/PLAN.md) · [Contributing](CONTRIBUTING.md)
