# TLCA 6. Can an algorithm decide whether a set of proper combinators is a basis?

**No. Even if we fix `K x y = x`, no algorithm can always tell whether K and a given three-argument rule form a basis.** Only the body of that rule varies. Given a machine and an input, we construct a rule that makes the pair a basis exactly when the machine halts.

[Read the review manuscript (PDF)](output/pdf/ternary.pdf) · [LaTeX](paper/ternary.tex) · [All sources (ZIP)](output/TLCA-6-LaTeX.zip) · [Lean theorem](formal/FrontierResearch/Packed.lean#L80) · [Halting reduction](formal/FrontierResearch/Halting.lean#L51) · [Proof guide](formal/README.md) · [Review record](reviews/2026-12-13-journal.md) · [Release v1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.1.0)

**Any one of the three arguments can carry the repetition.** Fix which one may repeat. Require each other argument to occur exactly once. For [each of the three choices](#what-if-only-one-argument-repeats), the basis problem is still undecidable under β-conversion alone.

**Both bounds are sharp.** [Craig’s theorem](formal/FrontierResearch/Minimum.lean#L51) rules out a single proper combinator. [Legrand’s bound](formal/FrontierResearch/BinaryBridge.lean#L188) rules out any number of rules if each takes at most two arguments. We prove undecidability at both limits together. The [first release](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) used thirteen rules.

**Scope.** This answers [Statman’s question](https://tlca.di.unito.it/opltlca/problem6.pdf) for all closed pure lambda terms under β-conversion. The sheet leaves equality implicit. We follow Barendregt. Broda and Damas solved the linear and affine cases for their respective targets. See [sources, credit and limits](sources/README.md). The proof is complete for this convention. We make no claim about decidability under βη or historical priority.

## What does the theorem say?

A proper rule binds all its arguments first. Its body can only apply, repeat or omit those arguments. A basis can express every closed pure lambda term by applying its rules to one another, even when the target has no normal form.

Adding `S f g x = f x (g x)` [gives a basis](formal/FrontierResearch.lean#L186). Adding `U f g x = f` gives two projections, which can never build the argument `g x` in `f (g x)` from fresh names.

A decision procedure for these pairs would decide halting. Lean checks [both directions](formal/FrontierResearch/Halting.lean#L51), including the case where the machine runs forever.

Positive instances are recognizable. Search for expressions representing S and K, with finite proofs of both conversions. The [criterion](formal/FrontierResearch.lean#L177) makes the search succeed on every basis. Together with the reduction this gives [completeness for the computably enumerable sets](research/claims/C034.md). The enumeration argument is ordinary mathematics.

## What if only one argument repeats?

[Q004](research/questions/Q004.md) is settled for every position. Fix K and a proper rule U with three arguments. In each row there is a computable family in which the pair is a basis exactly when the input machine halts. On that family, representing the indicated single closed term is equivalent to being a basis.

| Only argument repeated | Basis test | Single target with an undecidable test | What varies |
| --- | --- | --- | --- |
| [First](output/pdf/slot-first.pdf) | [Undecidable](research/claims/C099.md) | [Identity `λx.x`](formal/FrontierResearch/First1215OneTarget.lean) | One fixed block iterated at one site |
| [Middle](output/pdf/one-repeat.pdf) | [Undecidable](research/claims/C096.md) | [Identity `λx.x`](research/claims/C098.md) | [One fixed block iterated at one site](research/claims/C097.md) |
| [Last](output/pdf/slot-last.pdf) | [Undecidable](research/claims/C100.md) | [First of three `λa b c.a`](formal/FrontierResearch/Last1215OneTarget.lean) | Five copies of a test and two padding lengths, all set by one index |

In the last family **every pair represents the identity** via `U K K`. Returning the first of three requires discarding two more inputs. This separates the yes and no instances. The construction leaves the identity question for arbitrary last-repeat rules open.

The repetition count is unbounded. For each specified family the count alone identifies its member. A different body with the same counts can give a different answer. With zero or one occurrence, all the rules are affine and the pair cannot be a basis.

### What can be decided for smaller classes?

A [word test](research/claims/C075.md) decides an infinite class with unbounded multiplicity. When `t,b` occur once each and `x` occurs twice, [Lean proves](formal/FrontierResearch/SingleDecision.lean) that exactly two of the 60 bodies work with K, namely `t x (b x)` and `b x (t x)`. Allowing any one binder to occur twice gives [180 bodies](notes/2026-12-14-single-four.md). A [third basis](notes/2026-12-14-single-loop.md) appears, `b (t x) b`. The other 177 fail.

For **any** ternary rule with K, [one test suffices](notes/2026-12-14-single-uniform.md). Can the pair express `λa b y x.a x (b y)`? Each argument occurs just once in this target. The search for a witness is unbounded.

With three copies of `x`, [six of 280 bodies work](notes/2026-12-14-single-arity.md). The last exclusion, `b (t x) (x x)`, can remove at most one net operand on the way to a fresh head. Changing that last block to `S[x] x` for **any** nonleaf tree S on x [gives a basis](notes/2026-12-14-single-reuse.md). For example `b (t x) ((x x) x)` works.

With four copies of `x` and one each of `t` and `b`, [22 bodies work and 1,238 fail](notes/2026-12-15-linked/census.md). The grouping matters. The [last case](notes/2026-12-15-linked/answer.md), `b (t x) (x (x x))`, cannot express `λf x y.f` with K. The [Lean proof](formal/FrontierResearch/SingleLinked1215Net.lean) gives an exact bound on how many inputs a program can discard.

For arbitrary last-argument repetitions, [C056](research/claims/C056.md) reduces the remaining shapes to a search after two syntax checks. Give a closed program the fresh name F and then n copies of X. If it returns F with r operands, the gain is n − r. In the [last-position construction](research/claims/C101.md) the maximum gain is one on negative inputs and is unbounded on positive inputs. So even asking whether some gain exceeds two is undecidable. The sharp bound concerns this family.

For inner lists `b (t Q₁[x] … Qₙ[x] x) x`, [Lean decides mixtures of perfect trees and chains](notes/2026-12-14-single-shadow.md). A perfect tree starts at x and repeatedly squares itself. A chain starts at x and repeatedly applies one fixed perfect tree on the left. The pair is a basis exactly when some chain has at least two more links than there are later blocks. The [empty list](formal/FrontierResearch/SingleShadowDecision.lean) fails.

An [ordinary proof](notes/2026-12-14-single-table.md) also allows different perfect trees at each link when the innermost one is a nonleaf. Keep the same length test and check that some t or x occurs at even depth or some b at odd depth in the entire body.

For a perfect tree F of any height, `b (t x) F` [always fails](notes/2026-12-14-single-returns.md). With one more x, `b x (t x) F`, `t x (b x) F` and `b (t x x) F` work at every odd height.

A [mixed pair of trees](research/claims/C093.md) gives a basis at every multiplicity from 28. A [different construction](research/claims/C092.md) permits a change of state between returns. A [gain on an open input](research/claims/C094.md) leaves the closed case of that particular rule unresolved. These are written arguments with finite checks.

For two perfect trees P and R, `b P R (t x) x` [fails when P is a nonleaf or R has height at most two](research/claims/C088.md). When P is x, the rule works for R of height [four](research/claims/C090.md), [five or six by direct construction](research/claims/C089.md) and [seven or more in Lean](research/claims/C086.md). Height three with P equal to x remains [open](notes/2026-12-14-single-height-three.md).

If each primitive also has a finite simple type, [a syntactic test decides every case](notes/2026-12-14-single-direct.md). With the first argument repeated, the positive bodies are `b {t}ᵐ (tᴶ x) {t}ʳ` with J,r positive and m+J+r ≥ 3. Braces mean separate arguments. None work with the middle argument repeated. Programs and targets remain untyped. [Lean checks both directions](formal/FrontierResearch/SinglePowers.lean), including a [larger class defined by syntax](research/claims/C060.md).

For `b {t}ᵐ ρₜ(x) {t}ʳ`, m ≥ 0 and r ≥ 1, [a word test decides every case](notes/2026-12-14-single-unit.md). Read from x outwards, starting with L. Each L replaces v by t v, each D replaces v by v t. Every prefix needs at least as many L's as D's, with strictly more L's overall. The remaining tests depend on the leading and trailing counts. The [three checks for one leading copy](research/claims/C071.md) and [four for no leading copy and at least two trailing copies](research/claims/C074.md) are part of the [full table](notes/2026-12-14-single-unit.md).

For example, with no leading copy, `LLDL` works with one trailing copy and with three or more. With two it [gives every first-input projection](notes/2026-12-14-single-zero.md) including identity, yet cannot express `λx y.y x`. [Other families](notes/2026-12-14-single-return.md) also separate these tests.

A [separate argument](research/claims/C035.md) keeps two occurrence counts constant as the program grows. Both counts are still large.

[Further tests](reviews/2026-12-13-variants.md) cover simple types for each rule and the effect of adding η-conversion. Both decision questions remain open here.

## Check the proof

With Git, Python 3.12 and Lean 4.33.1 including Lake installed, run from this checkout

```sh
python3.12 scripts/check_formal.py
```

This builds the proof, checks the [axioms of 5,321 declarations](formal/audit.json) and replays the combined proof through Lean’s kernel. It uses no external Lean packages. To cross-check the [1,260 verdicts](results/linked-census.tsv), run `python3.12 -B notes/2026-12-15-linked/verify.py`.

For a clean checkout, all eight experiments and the same formal check, run the following from the repository root. Choose an output directory that does not yet exist.

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
```

For the first argument, run `python3.12 -B notes/2026-12-15-first/verify.py` to check the 199 theorems and their dependencies. See the [Lean proof](formal/FrontierResearch/First1215.lean), [guide](notes/2026-12-15-first/README.md) and [review](reviews/2026-12-15-first.md).

For the middle argument, run `python3.12 -B notes/2026-12-15-arbitrary/verify.py` to check the 242 theorem dependencies, literal inputs and kernel replay. See the [verification guide](notes/2026-12-15-arbitrary/verification.md) and [review](reviews/2026-12-15-arbitrary.md).

For the last argument, run `python3.12 -B notes/2026-12-15-last/verify.py` to check 263 theorems, both input tapes and the closed gain bound. See the [Lean proof](formal/FrontierResearch/Last1215.lean), [guide](notes/2026-12-15-last/README.md) and [review](reviews/2026-12-15-last.md).

For the earlier results, see the [source-pinned replay](results/single.json), [kernel log](results/single-formal.txt), [single-repeat review](reviews/2026-12-14-single.md) and [manuscript checks](reviews/2026-12-13-manuscript.md). The current paper gives the direct proof in one place. [Version 1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/blob/v1.1.0/output/pdf/ternary.pdf) retains the earlier presentation, including the three-rule variant.

## Papers and editable sources

| Result | Paper | Source |
| --- | --- | --- |
| Only the first argument repeats | [PDF](output/pdf/slot-first.pdf) | [LaTeX](paper/slot-first.tex) |
| Only the middle argument repeats | [PDF](output/pdf/one-repeat.pdf) | [LaTeX](paper/one-repeat.tex) |
| Only the last argument repeats | [PDF](output/pdf/slot-last.pdf) | [LaTeX](paper/slot-last.tex) |
| K and one ternary rule, with the halting proof | [PDF](output/pdf/ternary.pdf) | [LaTeX](paper/ternary.tex) |
| K and one six-argument rule | [PDF](output/pdf/two-rules.pdf) | [LaTeX](paper/two-rules.tex) |
| Original undecidability proof | [PDF](output/pdf/undecidability.pdf) | [LaTeX](paper/undecidability.tex) |
| Earlier lower bound | [PDF](output/pdf/lower-bound.pdf) | [LaTeX](paper/lower-bound.tex) |
| Two-target criterion | [PDF](output/pdf/two-targets.pdf) | [LaTeX](paper/two-targets.tex) |

Build all eight PDFs and the [standalone source ZIP](output/TLCA-6-LaTeX.zip) with Python 3.12 and Tectonic 0.17.0.

```sh
python3.12 paper/build.py
```

Each article contains its own bibliography. See the [build instructions](paper/README.md) and [edition checks](reviews/2026-12-13-journal.md).

## Authorship and review

Marcus Henglein directed the project. OpenAI Codex developed the argument, formalized it in Lean and drafted the papers. Two independent readers checked the [proof and formal statements](reviews/2026-12-13-manuscript.md). Separate [editorial reviews](reviews/2026-12-13-journal.md) cover the five revised papers. Earlier Codex reviews covered the [sharp bounds and reduction](reviews/2026-12-13-sharp.md), the [six-argument result](reviews/2026-12-13-pair.md) and the [original argument](reviews/2026-12-13-verdict.md). The [combined check](reviews/2026-12-15-positions.md) covers the three repetition positions. This version has had no external peer review.

[Cite v1.1.0](CITATION.cff) · [Sources and limits](sources/README.md) · [Research history](STATE.md) · [Claims and experiments](research/INDEX.md) · [Issue discussions](https://github.com/mhenglein/TLCA-6-basis-decision/issues?q=is%3Aissue+is%3Aclosed) · [Contributing](CONTRIBUTING.md)
