# TLCA 6. Is the proper combinator basis problem decidable?

**No. Even with K fixed, no algorithm can decide whether adding one proper combinator makes a basis.** The other rule can always take six arguments. [Every singleton fails](formal/FrontierResearch/Minimum.lean#L51), so two rules are the fewest possible.

[Four-page proof](output/pdf/two-rules.pdf) · [LaTeX](paper/two-rules.tex) · [Lean theorem](formal/FrontierResearch/Pair.lean#L110) · [Proof guide](formal/README.md)

## What counts as a basis?

A proper combinator binds all its arguments first. Its body uses only those arguments and application. It can repeat or omit arguments. For example, `K x y = x` drops `y`, and `S f g x = f x (g x)` uses `x` twice.

A set is complete if we can build every closed pure lambda term from its members using application alone, up to β-conversion. This includes terms with no normal form. [S and K together are complete](formal/FrontierResearch.lean#L186). [Identity alone is incomplete](formal/FrontierResearch/Controls.lean#L40).

We can **recognize** a basis. Search for two expressions that represent S and K, together with proofs of the conversions. [The criterion works both ways](formal/FrontierResearch.lean#L177). The search eventually succeeds on every complete input. A **decision procedure** would also have to stop and answer no on every incomplete input.

[Statman’s question](https://tlca.di.unito.it/opltlca/problem6.pdf) leaves equality implicit. We use [Barendregt’s convention](sources/README.md) for closed terms. The result concerns β-conversion alone. We make no claim about βη or historical priority.

## Why a decision procedure is impossible

Given a program, build a rule U. If the program returns zero, {K, U} is complete. If it returns one, {K, U} is incomplete. An expression can reuse any rule, including the rule that checks the computation. Repeating each test seven times rules out that shortcut in a shortest successful computation.

Now suppose a decider returns one for complete and zero for incomplete. Run it on the input constructed from its own program and index. Either answer forces the opposite conclusion.

The paper uses a classical theorem about representing computable functions. The [Lean proof](formal/FrontierResearch/Turing.lean#L201) instead simulates a Turing machine reading the actual binary input. A [separate mathematical proof](notes/2026-12-13-halting.md) shows that the problem is complete for the computably enumerable sets. This stronger classification is outside Lean.

## Check the proof

With Git, Python 3.12 and Lean 4.33.1 including Lake installed, run

```sh
git clone --branch main https://github.com/mhenglein/TLCA-6-basis-decision.git
cd TLCA-6-basis-decision
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [axioms of 506 declarations](results/pair-axioms.txt) and replays 34 modules through Lean’s kernel. It uses no external Lean packages.

For a clean checkout, all eight experiments and the same formal check, run the following from the repository root. Choose an output directory that does not yet exist.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

The [clean replay](results/pair.json) and [kernel log](results/pair-formal.txt) cover the two-rule proof. The [v1.0.0 release](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) preserves the earlier thirteen-rule result, verification receipt and checksums.

## Papers and editable sources

| Result | Paper | Source |
| --- | --- | --- |
| Two rules, one fixed | [PDF](output/pdf/two-rules.pdf) | [LaTeX](paper/two-rules.tex) |
| Original undecidability proof | [PDF](output/pdf/undecidability.pdf) | [LaTeX](paper/undecidability.tex) |
| Earlier lower bound | [PDF](output/pdf/lower-bound.pdf) | [LaTeX](paper/lower-bound.tex) |
| Two-target criterion | [PDF](output/pdf/two-targets.pdf) | [LaTeX](paper/two-targets.tex) |

To rebuild the PDFs in order from the repository root, use Tectonic 0.17.0 with the original timestamps.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic --outdir output/pdf paper/two-rules.tex
SOURCE_DATE_EPOCH=1797159103 tectonic --outdir output/pdf paper/undecidability.tex
SOURCE_DATE_EPOCH=1797136120 tectonic --outdir output/pdf paper/lower-bound.tex
SOURCE_DATE_EPOCH=1797121138 tectonic --outdir output/pdf paper/two-targets.tex
```

## Authorship and review

Marcus Henglein directed the project. OpenAI Codex developed the argument, formalized it in Lean and drafted the papers. Separate Codex agents reviewed the [two-rule result](reviews/2026-12-13-pair.md) and the [original argument](reviews/2026-12-13-verdict.md). This version has had no external peer review.

[How to cite](CITATION.cff) · [Sources and limits](sources/README.md) · [Research history](STATE.md) · [Claims and experiments](research/INDEX.md) · [Issue discussions](https://github.com/mhenglein/TLCA-6-basis-decision/issues?q=is%3Aissue+is%3Aclosed) · [Contributing](CONTRIBUTING.md)
