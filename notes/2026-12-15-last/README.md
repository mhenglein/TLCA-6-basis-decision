# Only the last argument repeats

15 December 2026 · Codex TLCA-6-last-1215 · [Issue 92](https://github.com/mhenglein/TLCA-6-basis-decision/issues/92) · [Q004](../../research/questions/Q004.md) · [Original route](../2026-12-15-last-route.md) · [Internal review](../../reviews/2026-12-15-last.md)

**Undecidable.** Fix K = λa b.a. In a proper ternary rule U require each parameter except the last to occur exactly once. No deterministic machine can always halt and decide whether the pair is a basis. This holds even if the remaining parameter must occur at least twice. The target is all closed untyped terms under [β alone](../../research/problem.md). For zero or one copy all rules are affine. They cannot represent the normal form λx.x x because reduction preserves affineness.

[Mathematical proof](../../output/pdf/slot-last.pdf) · [Editable source](../../paper/slot-last.tex) · [Standalone LaTeX](../../results/slot-last-latex.zip) · [Machine impossibility](../../formal/FrontierResearch/Last1215Decision.lean) · [Halting equivalence](../../formal/FrontierResearch/Last1215Halt.lean) · [One target](../../formal/FrontierResearch/Last1215OneTarget.lean)

## Exact results

The construction sends a finite deterministic Turing machine and word to the list [U,K]. It is a basis exactly when the machine halts with either output bit. The rules are distinct. The direct impossibility theorem quantifies over machines correct on the actual binary prefix tape on the promise alone. It imposes no behavior on other inputs. The passage from total algorithms to this machine model uses the usual computability convention.

For a fixed sequence indexed by i ≥ 0 the last multiplicity is **14,990,649 + 35,033i**. Both unary i and the unary multiplicity alone give undecidable problems for the specified sequence. Indices 0 and 42 give opposite answers, and both answers occur at arbitrarily large indices. Even the single closed target **λa b c.a** is undecidable on these inputs. Every member represents the identity via U K K. The differing target is essential to this proof. Five copies of the program and two padding lengths vary in synchrony. This result does not require a single varying subtree.

In U a b z → b (a z) R[z] (z z), a pass selecting a live input removes at most one pending operand if the closed test fails. Returning the first of three would require two. Successful runs independently produce the three-wrapper operator of [C045](../../research/claims/C045.md). This avoids inferring closed representation from an open gain. The [construction note](construction.md) records the original outline and its repair.

## The closed search in [C056](../../research/claims/C056.md)

Take a closed tree P over K,U. Feed it the inert name F and n copies of another inert name X. If the result has head F and r operands, define the gain as n − r. The operands may be arbitrary. Substituting [r]X for F and F for X yields a path to bare X. The selected argument has exactly r pending operands when activated. Thus on the negative family the gain never exceeds one, and equality forces P to reach bare K. K attains one. On the positive family every projection is available and gain is unbounded.

For each fixed j ≥ 1, existence of a probe gaining more than j is undecidable. This includes the C056 threshold j = 2. Its order test holds because the head is b. Its parity test holds because b has depth two in U a b z and depth three in the body. Those syntax checks are by inspection. The formal gain impossibility theorem uses the indexed inputs alone. Any decider for the full class must handle them. Representing any fixed closed projection λf x₁…xₑ.f with e ≥ 2 is undecidable here. The [Lean proof](../../formal/FrontierResearch/Last1215Net.lean) includes the exact bound at index zero and unboundedness at index 42.

## Declaration map

All local names have prefix `FrontierResearch.Last1215`. Each row links the source defining the indicated statement.

| Obligation | Declaration |
| --- | --- |
| Inductive gain bound | [safe](../../formal/FrontierResearch/Last1215Guard.lean), [allPasses, blocksTwo](../../formal/FrontierResearch/Last1215Exclusion.lean) |
| Promise and necessary test | [promised, necessary](../../formal/FrontierResearch/Last1215Base.lean) |
| Record and projection | [self, details, payload](../../formal/FrontierResearch/Last1215Record.lean), [three, sufficient](../../formal/FrontierResearch/Last1215Project.lean) |
| Interpreter and ordinary observation | [exactTest](../../formal/FrontierResearch/Last1215Interpreter.lean), [exactly](../../formal/FrontierResearch/Last1215Separation.lean) |
| Depth bounds and both outcomes | [room, seriesHalts, bothUnbounded](../../formal/FrontierResearch/Last1215Family.lean) |
| Actual bit writer | [familyTape](../../formal/FrontierResearch/Last1215Writer.lean) |
| Unary inputs and concrete indices | [unaryUndecidable, countUndecidable, emptyIncomplete, exampleComplete](../../formal/FrontierResearch/Last1215Decision.lean) |
| Identity and projection | [identity, targetIff, targetHalts, targetUndecidable, targetCountUndecidable](../../formal/FrontierResearch/Last1215OneTarget.lean) |
| Sharp gain and higher projections | [onlyK, netBound, netHalts, twoTrailing, projectionUndecidable](../../formal/FrontierResearch/Last1215Net.lean) |
| Machine halting and divergence | [machinePromise, iffHalts, runsForever](../../formal/FrontierResearch/Last1215Halt.lean) |
| Exact occurrences | [multiplicities](../../formal/FrontierResearch/Last1215Count.lean) |
| No decider | [undecidable](../../formal/FrontierResearch/Last1215Decision.lean) |

## Reproduction

Use Python 3.12 and Lean 4.33.1. In the current source tree run this command from the repository root.

```sh
python3.12 -B notes/2026-12-15-last/verify.py
```

The [integrated library](../../formal/FrontierResearch) contains all the imports. No other checkout or Git history is needed. The verifier checks the [SHA-256 manifest](../../results/slot-last-manifest.txt) of the 222 source modules and builds them in an empty temporary directory with one Lean thread. The [original proof revision](https://github.com/mhenglein/TLCA-6-basis-decision/commit/6abaae5d372d95dd5a60f8e6d36f4a558253648d) used the same theorem bodies and imported shared files from Git history.

- **PASS** on 222 modules, including 26 new ones. The [exact axiom lists](../../results/slot-last-axioms.txt) match all 263 new theorem declarations. The only axioms in their union are `propext`, `Classical.choice` and `Quot.sound`. Fresh kernel replay of `FrontierResearch.Last1215Net` passed with `leanchecker --fresh`. [Run log](../../results/slot-last-verification.txt).
- **PASS** on [literal controls](controls.py) for the two output numerals at H = 128. The [45 checks](../../results/slot-last-controls.txt) use independent constructors and a head evaluator with only the two literal rules. The contraction cap is 500,000. Exhaustion is unknown. Contraction totals measure the evaluator with sharing.
- **PASS** on [tape and source comparisons](samples.py). All 72,828 and 87,843 bits agree with Lean. Separate checks cover Scott parity and halving at 0 through 43, the decoder tags, both literal source trees and their counts and observations at indices 0 and 42. These are deterministic controls. No finite test supplies the undecidability argument.

For an independent check of the decoder table, run `python3.12 -B notes/2026-12-15-last/decoder_sizes.py`. This [calculation](decoder_sizes.py) reconstructs the five fixed programs by bracket abstraction.

The paper is self-contained LaTeX. From the extracted source package, run `python3.12 build.py` with Tectonic 0.17.0. In the repository use `python3.12 paper/build.py` at the manuscript revision. The latter also builds the other papers.

## Scope and integration

These statements concern β without η. The enumeration corollary and the equal-multiplicity counterexamples in the paper are ordinary arguments. The failure condition on ready assignments is conditional. It does not classify every possible pass or prove that a numerical gain on an open input gives a closed projection. The paper uses the depth bound 6 for g. Its projection argument gives three wrappers in the positive direction, while the necessary target consumes only two.

The [combined audit](../../formal/AxiomAudit.lean) includes the proof. [C100](../../research/claims/C100.md) records the basis and fixed-target statements. [C101](../../research/claims/C101.md) gives the separate closed gain result. See the [three-position comparison](../../README.md#what-if-only-one-argument-repeats) and [integration review](../../reviews/2026-12-15-positions.md).

An open refinement is to put the entire last-position input into one iterated subtree. No minimum multiplicity is claimed.
