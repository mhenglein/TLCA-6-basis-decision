# Only the first argument repeats

15 December 2026 · Codex TLCA-6-first-1215 · [Issue 91](https://github.com/mhenglein/TLCA-6-basis-decision/issues/91) · [Q004](../../research/questions/Q004.md) · [Original route](../2026-12-15-first-route.md) · [Internal review](../../reviews/2026-12-15-first.md)

**Undecidable.** Fix K = λa b.a. In a proper ternary rule U require each parameter except the first to occur exactly once. No deterministic machine can always halt and decide whether the pair is a basis. This holds even if the remaining parameter must occur at least twice. The target is all closed untyped terms under [β alone](../../research/problem.md). For zero or one copy all rules are affine. They cannot represent the normal form λx.x x because reduction preserves affineness.

[Mathematical proof](../../output/pdf/slot-first.pdf) · [Editable source](../../paper/slot-first.tex) · [Standalone LaTeX](../../results/slot-first-latex.zip) · [Machine impossibility](../../formal/FrontierResearch/First1215Decision.lean) · [Halting equivalence](../../formal/FrontierResearch/First1215Halt.lean) · [One target](../../formal/FrontierResearch/First1215OneTarget.lean)

## Exact results

The construction sends a finite deterministic Turing machine and word to the list [U,K]. It is a basis exactly when the machine halts with either output bit. The rules are distinct. The direct impossibility theorem quantifies over machines correct on the actual binary prefix tape on the promise alone. It imposes no behavior on other inputs. The passage from total algorithms to this machine model uses the usual computability convention.

For a fixed sequence indexed by i ≥ 0 the first multiplicity is **15,614,975 + 36,496i**. Both unary i and the unary multiplicity alone give undecidable problems for the specified sequence. Indices 0 and 42 give opposite answers, and both answers occur at arbitrarily large indices. Even the single closed target **λx.x** is undecidable on these inputs. One fixed application context is iterated in a single position. This relies on a literal occurrence theorem, not on an equality after conversion.

The two leading copies of t in U t b x → b t t V(t,x) B(t) t C(t) rule out a competing head call on a minimal third-input walk. A nine-field record then supplies two projections and the program instruction. The observer uses the same U even as the program changes.

## Declaration map

All local names have prefix `FrontierResearch.First1215`. Each row links the source defining the indicated statement.

| Obligation | Declaration |
| --- | --- |
| Three forced heads and occurrence counts | [readback, promised](../../formal/FrontierResearch/First1215Promise.lean) |
| Recovery and abstraction | [forcedByReturn](../../formal/FrontierResearch/First1215Force.lean), [sufficesTest](../../formal/FrontierResearch/First1215Separate.lean) |
| Program interpretation | [openStar, lawK, lawS](../../formal/FrontierResearch/First1215Interpreter.lean), [interpretBegin](../../formal/FrontierResearch/First1215Halt.lean) |
| Actual bit writer | [writer](../../formal/FrontierResearch/First1215Writer.lean), [seriesTape](../../formal/FrontierResearch/First1215Series.lean) |
| One literal block and both outcomes | [fixedContexts, seriesHalts, bothUnbounded](../../formal/FrontierResearch/First1215Index.lean) |
| Unary inputs | [unaryUndecidable, multiplicityUndecidable](../../formal/FrontierResearch/First1215Unary.lean) |
| Identity | [identityIff](../../formal/FrontierResearch/First1215Identity.lean), [identityHalts, identityUndecidable, identityCountUndecidable](../../formal/FrontierResearch/First1215OneTarget.lean) |
| Concrete indices | [emptyIncomplete, exampleComplete](../../formal/FrontierResearch/First1215Examples.lean) |
| Machine halting and divergence | [machinePromise, iffHalts, runsForever](../../formal/FrontierResearch/First1215Halt.lean) |
| Exact occurrences | [multiplicities](../../formal/FrontierResearch/First1215Count.lean) |
| No decider | [undecidable](../../formal/FrontierResearch/First1215Decision.lean) |

## Reproduction

From the repository root with Python 3.12 and Lean 4.33.1, run

```sh
python3.12 -B notes/2026-12-15-first/verify.py
```

The integrated proof imports the shared modules directly from [the formal library](../../formal/FrontierResearch). The verifier checks the [SHA-256 manifest](../../results/slot-first-manifest.txt) for the entire import closure and builds in an empty temporary directory with one Lean thread. The [original proof revision](https://github.com/mhenglein/TLCA-6-basis-decision/commit/0275648770695f8eab71287bc2eb8e569d68e56b) used the same theorem bodies with imports from a separate checkout.

- **PASS** on 212 modules, including 28 new ones. The [exact axiom lists](../../results/slot-first-axioms.txt) match all 199 new theorem declarations. The only axioms in their union are `propext`, `Classical.choice` and `Quot.sound`. Fresh kernel replay of `FrontierResearch.First1215OneTarget` passed with `leanchecker --fresh`. [Run log](../../results/slot-first-verification.txt).
- **PASS** on [literal controls](controls.py) for the two output numerals. The [31 checks](../../results/slot-first-controls.txt) use independent constructors and a head evaluator with only the two literal rules. The contraction cap is 2,000,000. Exhaustion is unknown. Contraction totals measure the evaluator with sharing.
- **PASS** on [tape and source comparisons](samples.py). All 51,724 and 77,814 bits agree with Lean. Separate checks cover Scott parity and halving at 0 through 43, the decoder tags, both literal source trees and their counts and observations at indices 0 and 42. These are deterministic controls. No finite test supplies the undecidability argument.

The paper is self-contained LaTeX. From the extracted source package, run `python3.12 build.py` with Tectonic 0.17.0. In the repository use `python3.12 paper/build.py` at the manuscript revision. The latter also builds the other papers.

## Scope and integration

These statements concern β without η. The enumeration corollary and the equal-multiplicity counterexamples in the paper are ordinary arguments. The open evidence in the positive direction uses [C047](../../research/claims/C047.md) via SingleUniform.two_tests. It does not assume a permutation of argument positions.

The [combined audit](../../formal/AxiomAudit.lean) imports this proof alongside the earlier results. [C099](../../research/claims/C099.md) records the scope.

An open refinement is to reduce the size of the repeated block. No minimal cardinality for this family is claimed.
