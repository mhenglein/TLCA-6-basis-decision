# Research state

15 December 2026. **The basis problem is undecidable even for K and one proper rule of arity three.** [Paper](output/pdf/ternary.pdf) · [Editable LaTeX](paper/ternary.tex) · [Decision theorem](formal/FrontierResearch/Packed.lean#L80) · [Direct halting reduction](formal/FrontierResearch/Halting.lean#L51).

The [problem](research/problem.md) allows erasure, repetition, arbitrary finite arity, the empty set and all closed pure targets. The sheet leaves equality implicit. Under the [closed β convention](sources/README.md) the decision question and both size bounds are settled here. The paper makes no claim about βη or priority. Full verification of the early Statman texts and external peer review remain outstanding.

[Version 1.1.0](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.1.0) packages the sharp bounds and the direct halting reduction. It includes the paper, editable LaTeX, verification receipt and checksums. [Issue 68](https://github.com/mhenglein/TLCA-6-basis-decision/issues/68) records the release checks.

[Issue 70](https://github.com/mhenglein/TLCA-6-basis-decision/issues/70) brings the direct proof and both lower bounds into one [review manuscript](paper/ternary.tex). See the [independent checks and reproduction record](reviews/2026-12-13-manuscript.md). The Lean statements and tagged releases are unchanged. [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) separately asks about two single-use parameters.

[Issue 84](https://github.com/mhenglein/TLCA-6-basis-decision/issues/84) updates all five papers to the [journal format](AGENTS.md#publication-standard). See the [edition and verification record](reviews/2026-12-13-journal.md) and [standalone sources](output/TLCA-6-LaTeX.zip). The formal development, theorem statements and versions remain unchanged.

## What remains under stronger restrictions

[One repeated parameter](research/questions/Q004.md) suffices in each of the three positions. [C099](research/claims/C099.md) treats the first argument, [C096](research/claims/C096.md) the middle and [C100](research/claims/C100.md) the last. The first two results use a single iterated block and also prove undecidability of the identity test. See [C097](research/claims/C097.md) and [C098](research/claims/C098.md) for the middle argument. In the last family the identity always works. The first of three is the hard target. [C101](research/claims/C101.md) also settles the closed gain search. See the [comparison](README.md#what-if-only-one-argument-repeats), [three papers](README.md#papers-and-editable-sources), [proof map](formal/README.md) and [combined review](reviews/2026-12-15-positions.md). Height three, general individual typability and βη remain separate.

Earlier restrictions and partial results follow. [C035](research/claims/C035.md) allows one count to grow but the two fixed counts exceed one. [C036](research/claims/C036.md) treats a common replacement tree. Lean now checks the [position lemma](research/claims/C037.md) and [C040](research/claims/C040.md), including both directions of the classification for all 60 two-copy bodies.

[C041](research/claims/C041.md) decides arbitrary blocks when the inner child is last. [C042](research/claims/C042.md) rules out unbounded prefix and iterate families. [C043](research/claims/C043.md) gives a positive family with the first parameter repeated, covering `b (t (t x)) t` with arbitrary leading copies and further nested t applications. [C044](research/claims/C044.md) extends the construction to any positive trailing count below the number of nested applications. One closed projection is the exact remaining test for that whole family.

[C045](research/claims/C045.md) reduces every remaining last-repeat shape, and the C044 family, to a [single head trace](notes/2026-12-14-single-tail.md). [C100](research/claims/C100.md) shows that existence of the required trace is undecidable even with two trailing blocks. See the [proofs and limits](notes/2026-12-14-single.md), [construction](notes/2026-12-14-single-series.md), [review](reviews/2026-12-14-single.md) and [3,915-declaration replay](results/single.json). These results are separate from the five earlier papers.

[C046](research/claims/C046.md) excludes both orders of `a x (aⁿ d)` for n ≥ 1. [C047](research/claims/C047.md) proves that the fixed target `λa b y x.a x (b y)` tests every K and ternary pair. Its representability remains undecidable on unrestricted inputs. [C048](research/claims/C048.md) proves that `b (t x) b` works, completing [all 180 four-leaf bodies](notes/2026-12-14-single-four.md) using all three names. Exactly three work.

[C049](research/claims/C049.md) proves a net arity bound for `b (t x) (x x)`. Exactly six of the 280 bodies with three x copies work. [C050](research/claims/C050.md) proves completeness in C044 when J = R = 1 and m is odd. [C051](research/claims/C051.md) gives two unbounded positive families with one trailing block. The smallest trailing square chain `b (t x) ((x x) x)` now works by [C076](research/claims/C076.md).

[C052](research/claims/C052.md) gives an exact leaf test for `b (t x) R[x]` once any projection of depth at least two is available. [C053](research/claims/C053.md) supplies such projections on chains of five or more factors of equal weight. [C054](research/claims/C054.md) reduces unbounded projection depth to a strict net gain on a single trace. No general search bound is known. [C076](research/claims/C076.md) removes the five-factor requirement in C053 by [reusing the stored term](notes/2026-12-14-single-reuse.md). Every nonempty chain works. [SingleReuse.right](formal/FrontierResearch/SingleReuse.lean) decides all `b (t x) (S[x] x)`. The [finite positive test](formal/FrontierResearch/SingleSymbolParity.lean) also accepts other trailing trees. [C095](research/claims/C095.md) excludes `b (t x) (x (x x))`.

[C077](research/claims/C077.md) gives the [sharp inner threshold](notes/2026-12-14-single-inner.md) of two for the second C051 family. In b (a Q₁[z] … Qₙ[z] z) z with square chains and right combs, one block of height at least n−i+2 at position i is necessary and sufficient. [SingleInnerDecision](formal/FrontierResearch/SingleInnerDecision.lean) also gives sufficient and necessary tests on unrestricted lists, with an undecided region.

[C078](research/claims/C078.md) gives a [selected-path exclusion](formal/FrontierResearch/SingleShadowTest.lean) for arbitrary ternary bodies. [Perfect trees and chains with a fixed perfect factor](notes/2026-12-14-single-shadow.md) can be mixed in C077. A chain must have at least two more links than there are later blocks, with one such chain sufficient. Alone, (z z) (z z) passes the old inner path and parity requirements but fails completeness.

[C091](research/claims/C091.md) extends this decision in ordinary mathematics to chains with independently chosen perfect factors and a nonleaf last factor. Check the whole-body parity as well. A [finite table](notes/2026-12-14-single-table.md) gives 1,143 more positive answers through nine total block leaves. After parity exclusions, 640 of 6,918 lists remain undecided by these tests. [C092](research/claims/C092.md) adds 68 positive single blocks by changing the returned term. Combined totals are 3,112 positive, 3,234 negative, 572 undecided. [C094](research/claims/C094.md) shows why a gain on an open term alone cannot settle the remaining five-leaf test by direct reuse.

[C079](research/claims/C079.md) compares activation times at self-application. For both orders it excludes [simultaneous lists of perfect trees](formal/FrontierResearch/SingleTimeLists.lean) with at least two trailing blocks. [C080](research/claims/C080.md) gives three new bases at a single trailing square. [C095](research/claims/C095.md) closes the last case at four copies of z. The [checked census](notes/2026-12-15-linked/census.md) gives 22 positive and 1,238 negative.

[C081](research/claims/C081.md) excludes b (a z) F at every perfect height including zero. [C082](research/claims/C082.md) gives [two sufficient equations](notes/2026-12-14-single-returns.md) for terminal trees, with three positive families at every odd perfect height. The test is incomplete.

[C083](research/claims/C083.md) excludes b (a z) with any number of trailing z (z z) blocks from two onwards. At one block [C085](research/claims/C085.md) forces two linked passes with positive total gain. [C095](research/claims/C095.md) rules out positive total gain when the selected copy supplies the final X. All positive numbers of right triples therefore fail.

[C084](research/claims/C084.md) excludes b P₁ … Pₘ (a z) z for m≥1 perfect blocks when the first is a nonleaf, and more generally under a path bound. For b z R (a z) z, [C086](research/claims/C086.md) gives bases for all perfect R of height at least seven and some irregular R. [C087](research/claims/C087.md) decides a sufficient table test with a linear padding bound. It misses infinitely many bases.

[C088](research/claims/C088.md) combines these results for two leading blocks. For perfect blocks the Lean test leaves four pairs, with first height zero and second height three to six. [C089](research/claims/C089.md) supplies ordinary proofs with checked programs at five and six. [C090](research/claims/C090.md) supplies an ordinary proof at four. Only (0,3) remains **open** in this slice. [C093](research/claims/C093.md) allows a second block F₃ (F₄ Z) for arbitrary Z and gives a [limit at height three](notes/2026-12-14-single-height-three.md) for the direct construction.

[C055](research/claims/C055.md) closes the even leading counts at J = R = 1. Exactly the positive counts work.

[C056](research/claims/C056.md) gives a uniform exclusion target for every last-repeat form. After the order and parity checks, incompleteness means all traces have gain at most the trailing block count. [C101](research/claims/C101.md) proves that the inequality is undecidable in general. On the negative inputs of the last-position reduction the sharp maximum gain is one.

[C057](research/claims/C057.md) supplies the missing gains for J ≤ R with R ≥ 2. Its [ordinary proof](notes/2026-12-14-single-powers.md), [C038](research/claims/C038.md) and the earlier exclusions decide the [individually simply typable case](research/questions/Q005.md) when two parameters occur once. Either restriction alone remains open.

[C058](research/claims/C058.md) extends that decision beyond simple typing. For earlier repetition, rule out a direct operand equal to its own repeated head. For last repetition, rule out the literal x x. The [Boolean test](formal/FrontierResearch/SingleSimple.lean) has an unconditional negative direction under this syntax promise. Its positive direction uses C057.

[C059](research/claims/C059.md) verifies the zero-leading construction in Lean for all J ≥ 1 and r ≥ 2. [C060](research/claims/C060.md) checks all remaining leading counts, so [SinglePowers](formal/FrontierResearch/SinglePowers.lean) proves the full decision and its typed corollary. In particular the intersection of [Q004](research/questions/Q004.md) and [Q005](research/questions/Q005.md) is decided in Lean. C096 answers Q004. Q005 remains open.

[C061](research/claims/C061.md) goes beyond the syntax promise. For the [specified path](notes/2026-12-14-single-word.md) from x, count t v as +1 and v t as −1, from the inside out. A negative prefix or a nonpositive total rules out completeness. In two families a positive total up to the trailing count also fails. No general converse is known.

[C062](research/claims/C062.md) removes the weight bound for both endings by testing closed exchange. It allows arbitrary leading trees at m ≥ 2 and a sequence of [sections with different coefficients](notes/2026-12-14-single-return.md). [C063](research/claims/C063.md) proves that open exchange and every closed first-input projection can coexist with failure of open composition and closed exchange.

For literal lists with m ≥ 2, [C064](research/claims/C064.md) excludes a single D before the final L's. With two or more consecutive D's instead, [C065](research/claims/C065.md) gives an [exact gain condition](notes/2026-12-14-single-ending.md) under nonnegative prefix balances and positive total d. [C066](research/claims/C066.md) constructs the required gain even when 1 ≤ d ≤ r. Thus [one Boolean test](formal/FrontierResearch/SingleWordDecision.lean) decides this whole word class. With both balance checks passed the word must be all L's or end in DD followed by one or more L's.

At m=0 or 1, [C067](research/claims/C067.md) obstructs closed exchange when the suffix after the last multiple D-run starts LD, also when no such run precedes it. At (m,r)=(0,1) a last such run of exactly two suffices. For m=1, [C068](research/claims/C068.md) reduces all remaining words to [one closed projection](notes/2026-12-14-single-one.md) after checking the balances and excluding terminal DD. In particular d>r then suffices.

At m=1,r≥2, [C069](research/claims/C069.md) supplies the projection for every L ending that passes the checks. [C070](research/claims/C070.md) proves the [Boolean decision](formal/FrontierResearch/SingleFinalDecision.lean) for all words in that range. Exactly the three C068 syntax checks are required. [C071](research/claims/C071.md) extends the same decision to m=1,r≥1 by a [two-state construction](notes/2026-12-14-single-cycle.md) for r=d=1. This decides all literal words with m,r≥1. At m=0,r=2, [C072](research/claims/C072.md) excludes every word starting LLD, ending L and having no DD, including LLDL. [C073](research/claims/C073.md) reduces all words at m=0,r≥2 to the three C068 tests, that extra exclusion and [one closed projection](notes/2026-12-14-single-blank.md).

[C074](research/claims/C074.md) supplies that projection and every other first-input projection from the three C068 tests alone. This includes all C072 exclusions. The [Boolean decision](formal/FrontierResearch/SingleZeroDecision.lean) is exact at m=0,r≥2. [C075](research/claims/C075.md) completes m=0,r=1. In that case impose the three C068 tests, exclude L alone and exclude a last run of two or more D's having length exactly two. [SingleUnitDecision.all](formal/FrontierResearch/SingleUnitDecision.lean) decides the entire literal class for m≥0 and r≥1. The [construction](notes/2026-12-14-single-unit.md) supplies unbounded gains even when the L count exceeds the D count by just one. [C096](research/claims/C096.md) gives undecidability outside the literal restriction.

[C039](research/claims/C039.md) proves the arity bound for [βη](research/questions/Q006.md) and gives a proper pair on which the two conventions differ. This ordinary argument leaves the βη decision question open. See the [readings, public release checks and gaps](reviews/2026-12-13-variants.md).

## Sharp bounds and halting

- [C031](research/claims/C031.md) uses three rules of arities 3, 2 and 3. [C033](research/claims/C033.md) combines two of their roles in a single ternary rule. The first operand selects which part of the rule runs and carries data for the computation.
- Craig’s [singleton obstruction](research/claims/C030.md) and Legrand’s [arity bound](research/claims/C032.md) both hold for closed β. Two rules and maximum arity three are necessary even for one positive instance.
- [C034](research/claims/C034.md) gives the equivalence with halting on a supplied machine input. The Lean reduction covers either terminal bit and excludes divergence. Enumerating positive certificates and changing the coding of finite sets are ordinary arguments. The [earlier proof](research/claims/C027.md) uses a different reduction.
- The [independent reviews](reviews/2026-12-13-sharp.md) and [clean replay](results/sharp.json) cover the combined result. See the [740 declarations](results/sharp-axioms.txt) and [56-module kernel check](results/sharp-formal.txt). [Issue 67](https://github.com/mhenglein/TLCA-6-basis-decision/issues/67) tracks publication, verification and branch cleanup. The repository retains the attempt history, the inconclusive [direct evaluation](notes/2026-12-13-packed.md) and the [binary substitution check](notes/2026-12-13-binary-bound.md).

## Earlier size results

[C029](research/claims/C029.md) proves undecidability for K plus one proper rule of arity six. It uses the three rules of [C028](research/claims/C028.md). See the [review](reviews/2026-12-13-pair.md), [LaTeX](paper/two-rules.tex) and [combined replay](results/pair.json) for 506 theorems and 34 modules.

## Original result and verification

- [Version 1.0.0](https://github.com/mhenglein/TLCA-6-basis-decision/releases/tag/v1.0.0) packages the four-page paper, the full verification receipt for the tagged commit and checksums. [Issue 51](https://github.com/mhenglein/TLCA-6-basis-decision/issues/51) records the release checks. The release retains the original thirteen-rule proof.
- [C025](research/claims/C025.md) proves the obstruction for thirteen rules with twelve fixed. It uses [C022](research/claims/C022.md) to force a single assignment over the input, then a shortest computation to recover an applied operation. There are separate [positive and negative controls](formal/FrontierResearch/Verdict.lean#L74).
- [C026](research/claims/C026.md) certifies the direct machine result. Lean proves that no Turing machine can decide even this restricted family on the literal binary syntax of the inputs. It verifies the syntax writer and every finite halting run.
- [Earlier proof replay](results/verdict.json) at [8347065](https://github.com/mhenglein/TLCA-6-basis-decision/tree/83470657b94adbfdff45285c2d40b41be272204c) covers 379 theorems, all 23 modules and eight experiments. See the [axiom readback](results/verdict-axioms.txt), [kernel result](results/verdict-formal.txt), [proof guide](formal/README.md) and [independent reviews](reviews/2026-12-13-verdict.md).
- [Q001](research/questions/Q001.md) has a negative answer in general. [C027](research/claims/C027.md) answers [Q002](research/questions/Q002.md) separately. The ordinary [halting reduction](notes/2026-12-13-halting.md) shows completeness for the computably enumerable sets. It needs only the two terminating output cases of the construction.

The [source audit](sources/README.md) is incomplete for the 1986 and 1993 Statman papers and the full 2022 chapter. No earlier full resolution was verified in the material checked. The result does not depend on a priority claim. Check [issue status](https://github.com/mhenglein/TLCA-6-basis-decision/issues) before taking any new work.

## Earlier milestones

The entries below describe what was known at the time of each attempt. Later milestones supersede references to outstanding work.

- [C001](research/claims/C001.md) gives the two closed witnesses. [Lean](formal/FrontierResearch.lean) checks both directions. See the [paper](output/pdf/two-targets.pdf) and [review](reviews/2026-12-13-witness.md).
- [C002](research/claims/C002.md) and [C003](research/claims/C003.md) give equivalent open tests in ordinary mathematics. An algorithm for all such tests would contradict C025.

## Lower bound and formal scope

[C011](research/claims/C011.md) proves NP-hardness for I,K,T plus one rule. Lean now checks the [first consumption of x](research/claims/C021.md), [both directions of simultaneous testing](research/claims/C022.md) and [the concrete reduction and its size](research/claims/C023.md). The last step uses the [count equations](research/claims/C010.md). The [paper](output/pdf/lower-bound.pdf) includes the remaining ordinary arguments about polynomial time and the starting problem. See the [independent reviews](reviews/2026-12-13-encoding.md) and the [193-theorem replay](results/encoding.json). The diagonal proof builds on the checking theorem.

## Tests on one unknown

[C012](research/claims/C012.md) decides finite projection tables and a corresponding family of proper inputs. [E003](experiments/records/E003.md) verifies 19,650 small tables and targeted controls. [Tronci’s undecidable system](sources/README.md) uses lambdas inside tests. [Q002](research/questions/Q002.md) explains why directly exposing the helpers fails. A next step is to force a non-projection operation using only applicative tests.

## Integration

The first combined proof snapshot is [ec7c19b](https://github.com/mhenglein/TLCA-6-basis-decision/tree/ec7c19bd1955ce8adf38f3bf2bbba313285cfdf4). See the [clean receipt](results/two-targets.json), [index](research/INDEX.md) and [issue 1](https://github.com/mhenglein/TLCA-6-basis-decision/issues/1) for integration and release. Consult the latest [issue comments](https://github.com/mhenglein/TLCA-6-basis-decision/issues) before claiming any path.

## Formal negative controls

[C004](research/claims/C004.md) checks the selector obstruction and the singleton identity in Lean. [Fresh replay](results/parallel.json) covers all 46 named theorems at [fa67fcf](https://github.com/mhenglein/TLCA-6-basis-decision/tree/fa67fcf82a767ab5ff96d86021d7350a28a7447b). See [issue 7](https://github.com/mhenglein/TLCA-6-basis-decision/issues/7) for the integration and scope release.

## Partial rejection test

[C005](research/claims/C005.md) excludes some candidates for the open composition test by inspecting the last argument. It also gives a set passing both scans that cannot realize composition. [Issue 8](https://github.com/mhenglein/TLCA-6-basis-decision/issues/8) records review and integration.

## Repeated arguments

With I,K,T given, a rule acting as p (p (q (q x))) makes a basis, while p (q (p (q x))) does not. See the [rejection proof](research/claims/C006.md), [construction](research/claims/C007.md), [replay](experiments/records/E001.md) and [review](reviews/2026-12-13-words.md). [Issue 12](https://github.com/mhenglein/TLCA-6-basis-decision/issues/12) asks about interleaving, including p q p q q.

[C008](research/claims/C008.md) also handles interleavings with a strictly longest final run, including p q p q q. See [E002](experiments/records/E002.md). The tied case p p q p q lies outside those tests. [C014](research/claims/C014.md) supplies a witness checked by [E004](experiments/records/E004.md). See the [combined review](reviews/2026-12-13-tables.md) and [four-experiment receipt](results/tie.json).

## Finite observations

[C015](research/claims/C015.md) rules out uniquely forcing the flip or any proper non-projection by finite identity tests on arbitrary closed assignments. This is an ordinary argument. The remaining possibility is to constrain only what a computation needs at reachable states. C025 later used membership in the input trees to do this.

## Nested identity equations

[C016](research/claims/C016.md) gives a decision algorithm for arbitrary nesting with one arity per unknown. The explicit equations are NP-complete. A family of finite proper bases has the same decision answers by an effective translation. [E005](experiments/records/E005.md) checks the construction. The mixed-arity counterexample in the [proof](notes/2026-12-13-transition.md) prevents turning that translation directly into an algorithm for arbitrary inputs.

The [clean replay](results/ranked.json) covers all five experiments. The [review](reviews/2026-12-13-transition.md) also covers [C017](research/claims/C017.md), which rules out an attempt to guard the flip in place of composition. Neither result changes the formal inventory. The first unhandled case for this approach is the relation between a bare symbol and its unary application.

## Bare and applied operations

[C018](research/claims/C018.md) resolves the preceding case of a bare symbol and its unary application. In fact the equation algorithm allows zero and any single positive arity per operation. A different translation now handles the earlier four-row counterexample. See [the proof](notes/2026-12-13-bare.md), [E006](experiments/records/E006.md), the [review](reviews/2026-12-13-bare.md) and the [six-experiment replay](results/bare.json). The next unsupported case has two positive arities, such as F a and F a b. Even an algorithm for arbitrary identity equations would still have to be related to arbitrary proper inputs.

## Shorter calls

[C019](research/claims/C019.md) permits many positive arities when every shorter use is still waiting for the operand that will be selected. This is a restriction on solutions. See [E007](experiments/records/E007.md) and the [counterexample](notes/2026-12-13-stages.md) to using rejection for unrestricted inputs. An already supplied selected operand still needs separate analysis.

## Counting arguments

[C020](research/claims/C020.md) permits arbitrary nested erasers and projection leaves with fixed arity for each unknown. This handles K z and K (K z) in [Q002](research/questions/Q002.md) after eliminating forced projections. The [proof](notes/2026-12-13-delays.md) also supplies proper inputs with matching answers. [E008](experiments/records/E008.md) checks the counts and the constructed lambda assignments. C019 and C020 are separate results. A partially supplied unknown that calls an operand with its own computed argument still needs a consistent treatment. C025 rules out an effective transfer of all inputs to any decidable problem.

The [review](reviews/2026-12-13-delays.md) covers both the count bound and the direct transfer. The [clean replay](results/delays.json) covers eight experiments.

## A limit on using the checking rule

[C024](research/claims/C024.md) gives six equations with a closed lambda solution and no solution over the literal checking input. The [proof](notes/2026-12-13-payload.md) works even with further proper rules that omit their final input or put it at the head. One assignment of minimum total head length would have to pass a common restriction on all rows ending with their only z. The example violates that restriction. See [review and controls](reviews/2026-12-13-payload.md). This result is ordinary mathematics. The Lean inventory is unchanged.
