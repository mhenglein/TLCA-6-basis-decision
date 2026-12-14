# TLCA 6. Can an algorithm decide whether a set of proper combinators is a basis?

**No. Even if we fix `K x y = x`, no algorithm can always tell whether K and a given three-argument rule form a basis.** Only the body of that rule varies. Given a machine and an input, we construct a rule that makes the pair a basis exactly when the machine halts.

[Read the review manuscript (PDF)](output/pdf/ternary.pdf) · [LaTeX](paper/ternary.tex) · [All sources (ZIP)](output/TLCA-6-LaTeX.zip) · [Lean theorem](formal/FrontierResearch/Packed.lean#L80) · [Halting reduction](formal/FrontierResearch/Halting.lean#L51) · [Proof guide](formal/README.md) · [Review record](reviews/2026-12-13-journal.md) · [Release v1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.1.0)

[Four syntax checks](research/claims/C074.md) decide the literal word case with no leading copy and at least two trailing copies. This extends the [one-leading result](research/claims/C071.md). General one-repeat rules remain open.

For [literal words with one leading copy](research/claims/C071.md) and any positive number of trailing copies, three syntax checks now decide the basis question. With no leading copy and two trailing copies, [another exclusion](research/claims/C072.md) applies. The general one-repeat question remains open.

**Both bounds are sharp.** [Craig’s theorem](formal/FrontierResearch/Minimum.lean#L51) rules out a single proper combinator. [Legrand’s bound](formal/FrontierResearch/BinaryBridge.lean#L188) rules out any number of rules if each takes at most two arguments. We prove undecidability at both limits together. The [first release](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) used thirteen rules.

**Scope.** This answers [Statman’s question](https://tlca.di.unito.it/opltlca/problem6.pdf) for all closed pure lambda terms under β-conversion. The sheet leaves equality implicit. We follow Barendregt. Broda and Damas solved the linear and affine cases for their respective targets. See [sources, credit and limits](sources/README.md). The proof is complete for this convention. We make no claim about decidability under βη or historical priority.

## What does the theorem say?

A proper rule binds all its arguments first. Its body can only apply, repeat or omit those arguments. A basis can express every closed pure lambda term by applying its rules to one another, even when the target has no normal form.

Adding `S f g x = f x (g x)` [gives a basis](formal/FrontierResearch.lean#L186). Adding `U f g x = f` gives two projections, which can never build the argument `g x` in `f (g x)` from fresh names.

A decision procedure for these pairs would decide halting. Lean checks [both directions](formal/FrontierResearch/Halting.lean#L51), including the case where the machine runs forever.

Positive instances are recognizable. Search for expressions representing S and K, with finite proofs of both conversions. The [criterion](formal/FrontierResearch.lean#L177) makes the search succeed on every basis. Together with the reduction this gives [completeness for the computably enumerable sets](research/claims/C034.md). The enumeration argument is ordinary mathematics.

## What if only one argument repeats?

The [general question](research/questions/Q004.md) remains **open**. When `t,b` occur once each and `x` occurs twice, [Lean proves](formal/FrontierResearch/SingleDecision.lean) that exactly two of the 60 bodies work with K, namely `t x (b x)` and `b x (t x)`. Allowing any one binder to occur twice gives [180 bodies](notes/2026-12-14-single-four.md). A [third basis](notes/2026-12-14-single-loop.md) appears, `b (t x) b`. The other 177 fail.

For **any** ternary rule with K, [one test suffices](notes/2026-12-14-single-uniform.md). Can the pair express `λa b y x.a x (b y)`? Each argument occurs just once in this target. The search for a witness is unbounded.

With three copies of `x`, [six of 280 bodies work](notes/2026-12-14-single-arity.md). The last exclusion, `b (t x) (x x)`, can remove at most one net operand on the way to a fresh head. [Larger repeated blocks](notes/2026-12-14-single-chain.md) can erase arbitrarily many.

For arbitrarily many copies of `x`, [one criterion covers every shape](notes/2026-12-14-single-threshold.md). After the syntactic checks, a rule with `r` trailing blocks works exactly when some closed program reaches its marked input with more than `r` net operands removed. Whether that search can be bounded is open.

If each primitive also has a finite simple type, [a syntactic test decides every case](notes/2026-12-14-single-direct.md). With the first argument repeated, the positive bodies are `b {t}ᵐ (tᴶ x) {t}ʳ` with J,r positive and m+J+r ≥ 3. Braces mean separate arguments. None work with the middle argument repeated. Programs and targets remain untyped. [Lean checks both directions](formal/FrontierResearch/SinglePowers.lean), including a [larger class defined by syntax](research/claims/C060.md).

For repetition of the first argument, [an infinite family](notes/2026-12-14-single-return.md) passes every first-input projection test, including identity, yet cannot express `λx y.y x`. For `b {t}ᵐ ρₜ(x) {t}ʳ` with m ≥ 2 and r ≥ 1, read a word starting from x. Each L replaces v by t v and each D replaces v by v t. Start with L. [The pair works exactly when](notes/2026-12-14-single-word-decision.md) every prefix has at least as many L's as D's, the whole word has more L's, and either D is absent or the word ends in DD followed by one or more L's.

With one leading copy and any positive trailing count, [the same balance tests apply](notes/2026-12-14-single-cycle.md). Exclude terminal DD and any suffix starting LD after the last run of two or more D's. If there is no such run, test the whole word for initial LD. For example `LLDL` works with one leading copy. A second leading copy rules it out. With no leading copy and two trailing copies, [it fails again](notes/2026-12-14-single-hits.md), as does every word starting LLD, ending L and containing no DD.

With no leading copy and at least two trailing copies, [these checks decide every word](notes/2026-12-14-single-zero.md). For example `LLDL` works with three trailing copies. With two it still gives every first-input projection, yet fails closed exchange and open composition.

A [separate argument](research/claims/C035.md) keeps two occurrence counts constant as the program grows. Both counts are still large.

[Further tests](reviews/2026-12-13-variants.md) cover simple types for each rule and the effect of adding η-conversion. Both decision questions remain open here.

## Check the proof

With Git, Python 3.12 and Lean 4.33.1 including Lake installed, run from this checkout

```sh
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [axioms of 3,136 declarations](results/single-axioms.txt) and replays 355 modules through Lean’s kernel. It uses no external Lean packages.

For a clean checkout, all eight experiments and the same formal check, run the following from the repository root. Choose an output directory that does not yet exist.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

See the [source-pinned replay](results/single.json), [kernel log](results/single-formal.txt), [single-repeat review](reviews/2026-12-14-single.md) and [manuscript checks](reviews/2026-12-13-manuscript.md). The current paper gives the direct proof in one place. [Version 1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/blob/v1.1.0/output/pdf/ternary.pdf) retains the earlier presentation, including the three-rule variant.

## Papers and editable sources

| Result | Paper | Source |
| --- | --- | --- |
| K and one ternary rule, with the halting proof | [PDF](output/pdf/ternary.pdf) | [LaTeX](paper/ternary.tex) |
| K and one six-argument rule | [PDF](output/pdf/two-rules.pdf) | [LaTeX](paper/two-rules.tex) |
| Original undecidability proof | [PDF](output/pdf/undecidability.pdf) | [LaTeX](paper/undecidability.tex) |
| Earlier lower bound | [PDF](output/pdf/lower-bound.pdf) | [LaTeX](paper/lower-bound.tex) |
| Two-target criterion | [PDF](output/pdf/two-targets.pdf) | [LaTeX](paper/two-targets.tex) |

Build all five PDFs and the [standalone source ZIP](output/TLCA-6-LaTeX.zip) with Python 3.12 and Tectonic 0.17.0.

```sh
python3.12 paper/build.py
```

Each article contains its own bibliography. See the [build instructions](paper/README.md) and [edition checks](reviews/2026-12-13-journal.md).

## Authorship and review

Marcus Henglein directed the project. OpenAI Codex developed the argument, formalized it in Lean and drafted the papers. Two independent readers checked the [proof and formal statements](reviews/2026-12-13-manuscript.md). Separate [editorial reviews](reviews/2026-12-13-journal.md) cover the five revised papers. Earlier Codex reviews covered the [sharp bounds and reduction](reviews/2026-12-13-sharp.md), the [six-argument result](reviews/2026-12-13-pair.md) and the [original argument](reviews/2026-12-13-verdict.md). This version has had no external peer review.

[Cite v1.1.0](CITATION.cff) · [Sources and limits](sources/README.md) · [Research history](STATE.md) · [Claims and experiments](research/INDEX.md) · [Issue discussions](https://github.com/mhenglein/TLCA-6-basis-decision/issues?q=is%3Aissue+is%3Aclosed) · [Contributing](CONTRIBUTING.md)
