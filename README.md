# TLCA 6. Is the proper combinator basis problem decidable?

**No. Under β-conversion, no algorithm can always decide whether a finite set of proper combinators is complete.** This holds even for 13 distinct rules with at most 15 arguments each. Twelve rules stay fixed. Only one body varies.

[Four-page paper](output/pdf/undecidability.pdf) · [Lean theorem](formal/FrontierResearch/Turing.lean#L194) · [Proof guide](formal/README.md) · [Release and verification files](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0)

## What counts as a basis?

A proper combinator binds all its arguments first. Its body uses only those arguments and application. It can repeat or omit arguments. For example, `K x y = x` drops `y`, and `S f g x = f x (g x)` uses `x` twice.

A set is complete if we can build every closed pure lambda term from its members using application alone, up to β-conversion. This includes terms with no normal form. [S and K together are complete](formal/FrontierResearch.lean#L186). [Identity alone is incomplete](formal/FrontierResearch/Controls.lean#L40).

We can **recognize** a basis. Search for two expressions that represent S and K, together with proofs of the conversions. [The criterion works both ways](formal/FrontierResearch.lean#L177). The search eventually succeeds on every complete input. A **decision procedure** would also have to stop and answer no on every incomplete input.

[Statman’s question](https://tlca.di.unito.it/opltlca/problem6.pdf) leaves equality implicit. We use [Barendregt’s convention](sources/README.md) for closed terms. The result concerns β-conversion alone. We make no claim about βη or historical priority.

## Why a decision procedure is impossible

From a program, we construct a set that is complete if the program returns zero and incomplete if it returns one. An expression can reuse any rule, including the rule that checks the computation. Repeating each test seven times rules out that shortcut in a shortest successful computation.

Now suppose a decider returns one for complete and zero for incomplete. Run it on the input constructed from its own program and index. Either answer forces the opposite conclusion.

The paper uses a classical theorem about representing computable functions. The [Lean proof](formal/FrontierResearch/Turing.lean#L201) instead simulates a Turing machine reading the actual binary input. A [separate mathematical proof](notes/2026-12-13-halting.md) shows that the problem is complete for the computably enumerable sets. This stronger classification is outside Lean.

## Check the proof

With Git, Python 3.12 and Lean 4.33.1 including Lake installed, run

```sh
git clone --branch v1.0.0 https://github.com/mhenglein/TLCA-6-basis-decision.git
cd TLCA-6-basis-decision
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [axioms of 379 declarations](results/verdict-axioms.txt) and replays 23 modules through Lean’s kernel. It uses no external Lean packages.

For a clean checkout, all eight experiments and the same formal check, run the following from the repository root. Choose an output directory that does not yet exist.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

The [v1.0.0 release](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) includes the receipt for the tagged commit and file checksums. The [earlier receipt](results/verdict.json) records the proof at [8347065](https://github.com/mhenglein/TLCA-6-basis-decision/tree/83470657b94adbfdff45285c2d40b41be272204c).

To rebuild the [paper](paper/undecidability.tex) with Tectonic 0.17.0 and the original timestamp, run

```sh
SOURCE_DATE_EPOCH=1797159103 tectonic --outdir output/pdf paper/undecidability.tex
```

## Authorship and review

Marcus Henglein directed the project. OpenAI Codex developed the argument, formalized it in Lean and drafted the paper. Separate Codex agents [reviewed the mathematics and formalization](reviews/2026-12-13-verdict.md). This version has had no external peer review.

[How to cite](CITATION.cff) · [Sources and limits](sources/README.md) · [Research history](STATE.md) · [Claims and experiments](research/INDEX.md) · [Issue discussions](https://github.com/mhenglein/TLCA-6-basis-decision/issues?q=is%3Aissue+is%3Aclosed) · [Contributing](CONTRIBUTING.md)
