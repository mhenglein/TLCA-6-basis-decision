# TLCA 6. Can an algorithm decide whether a set of proper combinators is a basis?

**No. Even if we fix `K x y = x`, no algorithm can always tell whether K and a given three-argument rule form a basis.** Only the body of that rule varies. Given a machine and an input, we construct a rule that makes the pair a basis exactly when the machine halts.

[Read the review manuscript (PDF)](output/pdf/ternary.pdf) · [LaTeX](paper/ternary.tex) · [Lean theorem](formal/FrontierResearch/Packed.lean#L80) · [Halting reduction](formal/FrontierResearch/Halting.lean#L51) · [Proof guide](formal/README.md) · [Review record](reviews/2026-12-13-manuscript.md) · [Release v1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.1.0)

**Both bounds are sharp.** [Craig’s theorem](formal/FrontierResearch/Minimum.lean#L51) rules out a single proper combinator. [Legrand’s bound](formal/FrontierResearch/BinaryBridge.lean#L188) rules out any number of rules if each takes at most two arguments. We prove undecidability at both limits together. The [first release](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) used thirteen rules.

**Scope.** This answers [Statman’s question](https://tlca.di.unito.it/opltlca/problem6.pdf) for all closed pure lambda terms under β-conversion. The sheet leaves equality implicit. We follow Barendregt. Broda and Damas solved the linear and affine cases for their respective targets. See [sources, credit and limits](sources/README.md). The proof is complete for this convention. We make no claim about decidability under βη or historical priority.

## What does the theorem say?

A proper rule binds all its arguments first. Its body can only apply, repeat or omit those arguments. A basis can express every closed pure lambda term by applying its rules to one another, even when the target has no normal form.

Adding `S f g x = f x (g x)` [gives a basis](formal/FrontierResearch.lean#L186). Adding `U f g x = f` gives two projections, which can never build the argument `g x` in `f (g x)` from fresh names.

A decision procedure for these pairs would decide halting. Lean checks [both directions](formal/FrontierResearch/Halting.lean#L51), including the case where the machine runs forever.

Positive instances are recognizable. Search for expressions representing S and K, with finite proofs of both conversions. The [criterion](formal/FrontierResearch.lean#L177) makes the search succeed on every basis. Together with the reduction this gives [completeness for the computably enumerable sets](research/claims/C034.md). The enumeration argument is ordinary mathematics.

## What if only one argument repeats?

The [general case](research/questions/Q004.md) remains open. Suppose the last argument `x` repeats, the other two occur once each and the body contains no `x x`. We give an [exact test](notes/2026-12-13-corners.md) on paper. With two copies of `x`, only `t x (b x)` and `b x (t x)` work out of all 60 bodies. Lean checks the [positive family and a substitution test](formal/FrontierResearch/LastBlock.lean#L155).

A [separate argument](research/claims/C035.md) keeps two occurrence counts constant as the program grows. Both counts are still large.

[Further tests](reviews/2026-12-13-variants.md) cover simple types for each rule and the effect of adding η-conversion. Both decision questions remain open here.

## Check the proof

With Git, Python 3.12 and Lean 4.33.1 including Lake installed, run

```sh
git clone --branch main https://github.com/mhenglein/TLCA-6-basis-decision.git
cd TLCA-6-basis-decision
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [axioms of 753 declarations](results/block-axioms.txt) and replays 57 modules through Lean’s kernel. It uses no external Lean packages.

For a clean checkout, all eight experiments and the same formal check, run the following from the repository root. Choose an output directory that does not yet exist.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

See the [clean replay](results/block.json), [kernel log](results/block-formal.txt) and [independent checks](reviews/2026-12-13-manuscript.md). The current paper gives the direct proof in one place. [Version 1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/blob/v1.1.0/output/pdf/ternary.pdf) retains the earlier presentation, including the three-rule variant.

## Papers and editable sources

| Result | Paper | Source |
| --- | --- | --- |
| K and one ternary rule, with the halting proof | [PDF](output/pdf/ternary.pdf) | [LaTeX](paper/ternary.tex) |
| K and one six-argument rule | [PDF](output/pdf/two-rules.pdf) | [LaTeX](paper/two-rules.tex) |
| Original undecidability proof | [PDF](output/pdf/undecidability.pdf) | [LaTeX](paper/undecidability.tex) |
| Earlier lower bound | [PDF](output/pdf/lower-bound.pdf) | [LaTeX](paper/lower-bound.tex) |
| Two-target criterion | [PDF](output/pdf/two-targets.pdf) | [LaTeX](paper/two-targets.tex) |

To rebuild the PDFs in order from the repository root, use Tectonic 0.17.0 with the original timestamps.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic --outdir output/pdf paper/ternary.tex
SOURCE_DATE_EPOCH=1797120000 tectonic --outdir output/pdf paper/two-rules.tex
SOURCE_DATE_EPOCH=1797159103 tectonic --outdir output/pdf paper/undecidability.tex
SOURCE_DATE_EPOCH=1797136120 tectonic --outdir output/pdf paper/lower-bound.tex
SOURCE_DATE_EPOCH=1797121138 tectonic --outdir output/pdf paper/two-targets.tex
```

## Authorship and review

Marcus Henglein directed the project. OpenAI Codex developed the argument, formalized it in Lean and drafted the papers. Two fresh internal readers checked the [current manuscript and formal statements](reviews/2026-12-13-manuscript.md). Earlier Codex reviews covered the [sharp bounds and reduction](reviews/2026-12-13-sharp.md), the [six-argument result](reviews/2026-12-13-pair.md) and the [original argument](reviews/2026-12-13-verdict.md). This version has had no external peer review.

[Cite v1.1.0](CITATION.cff) · [Sources and limits](sources/README.md) · [Research history](STATE.md) · [Claims and experiments](research/INDEX.md) · [Issue discussions](https://github.com/mhenglein/TLCA-6-basis-decision/issues?q=is%3Aissue+is%3Aclosed) · [Contributing](CONTRIBUTING.md)
