# Review of the three repetition positions

15 December 2026 · [Q004](../research/questions/Q004.md) · [Integration record and final checks](https://github.com/mhenglein/TLCA-6-basis-decision/issues/92) · [Comparison](../README.md#what-if-only-one-argument-repeats)

## What was integrated

The two parents are [main 613ee135](https://github.com/mhenglein/TLCA-6-basis-decision/commit/613ee135911f68b689326a468211e27d65c8a312) and [the released last-position proof b3aabe44](https://github.com/mhenglein/TLCA-6-basis-decision/commit/b3aabe44a87dc480d7f1a1b03ca350ce7b38f694). The former contains [the first position](https://github.com/mhenglein/TLCA-6-basis-decision/commit/90f1fd0ffd5ac0619f02f4011a787edfbbf6413f) and [the middle position](https://github.com/mhenglein/TLCA-6-basis-decision/commit/3b14b307e956203768a62b7fb1761f28ea984400). The last proof shares the middle construction's source machine and decoder.

The question fixes K and a proper ternary rule U. Each of the other two arguments occurs exactly once in the literal body. With an unbounded number of copies in the chosen position, no machine can decide the basis property on that promise. All three constructions use [closed β-conversion](../research/problem.md) without η. Each reduction checks both directions, including halting with either output bit. The writers produce actual binary inputs. The machines need no specified behaviour outside the promise.

| Repeated argument | Halting equivalence | Deciding a single target | Audited declarations |
| --- | --- | --- | ---: |
| First | [C099](../research/claims/C099.md) | [Identity](../formal/FrontierResearch/First1215OneTarget.lean) | 199 |
| Middle | [C096](../research/claims/C096.md) | [Identity](../research/claims/C098.md) | 242 |
| Last | [C100](../research/claims/C100.md) | [First of three](../formal/FrontierResearch/Last1215OneTarget.lean) | 263 |

These target equivalences are specific to each construction. In the last one, U K K always represents λx.x. Even the negative member at index zero does so. The term λa b c.a requires two discards. If the test fails, the pass bound permits at most one. A successful test independently constructs the [three-wrapper term](../formal/FrontierResearch/Last1215Project.lean). An open computation alone does not establish a closed projection.

For [C101](../research/claims/C101.md) the output may still have r operands. Simultaneous substitution marks the selected argument with r wrappers. These consume exactly the remaining operands. The [formal bound](../formal/FrontierResearch/Last1215Net.lean) applies to the constructed family with sufficient even padding. On negatives the maximum is one, attained by K. On positives there is no finite bound. This proves undecidability of the strict test in [C056](../research/claims/C056.md) already at two trailing blocks. The two syntax checks for these bodies follow by inspection. No uniform upper bound on all other negative bodies is claimed.

The [first](2026-12-15-first.md), [middle](2026-12-15-arbitrary.md) and [last](2026-12-15-last.md) reviews record the paper reconstructions, objections, repairs and remaining limits. Review was internal, with AI readers. There has been no external peer review.

## Proof and audit checks

- The 26 files moved from the last worker directory to the shared Lean library changed only by qualifying imports. The [new entry point](../formal/FrontierResearch/Last1215.lean) imports the last theorem module. The [verifier](../notes/2026-12-15-last/verify.py) reads its entire dependency set locally. I matched the 222 source files with the released worker and its [shared pin](https://github.com/mhenglein/TLCA-6-basis-decision/commit/1b7f567be2a2888453b7895c284a915205bdf98e) after import qualification.
- The first integration preflight rejected a manifest sorted by path components. Sorting by the complete path string fixed the ordering without changing any source hash. [Integrated manifest](../results/slot-last-manifest.txt) SHA-256 `26de41e8abea65ad894de2fe06c684c3b28f7b4c350d4244d74225406136e7aa`.
- A separate read-only reviewer checked the migrated sources, import resolution, targets, strict gain threshold and equality case. The reviewer also checked the [axiom reports](../results/slot-last-axioms.txt) against both inventories and flagged the partially staged move. The staged paths, verifier and manifest passed the final comparison together. I counted declarations by module prefix. The 702 declarations under `SingleLinked1215` belong to the earlier four-copy proof. The middle reduction is `SingleArbitrary1215` with 242.
- `LEAN_NUM_THREADS=1 python3.12 -B notes/2026-12-15-last/verify.py` passed. See the [log](../results/slot-last-verification.txt) for the 45 literal checks, exact tape comparisons, indices 0 and 42, 222 modules, 263 exact axiom lists and fresh replay of `FrontierResearch.Last1215Net`. The finite checks test the implementation. Undecidability follows from the reductions.
- The combined check passed with `LEAN_NUM_THREADS=1 python3.12 -B scripts/check_formal.py --release` on Lean 4.33.1. Its [inventory](../formal/audit.json) has 5,321 declarations in 481 modules, including the three groups above. SHA-256 `44b60e5767f0c1757783c209298ba59a3ca1cb8a3b8474c0fbae28be597ff270`. The clean temporary build matched every exact axiom list. The only dependencies in those lists were `propext`, `Classical.choice` and `Quot.sound`. `leanchecker --fresh AxiomAudit` passed. The verified Git tree for `formal/` was `dbff6370fbe4d4684dbd3122acb9dbd13dfd6ee8`.

## Manuscripts and sources

With Tectonic 0.17.0, `python3.12 -B paper/build.py --cached --out <fresh-directory>` produced eight PDFs and the [LaTeX package](../output/TLCA-6-LaTeX.zip). I ran the builder again in the extracted package. All PDFs and the ZIP agreed byte for byte. The logs showed no missing glyphs, unresolved references, citation or box warnings. The seven earlier PDFs match the first parent, including [the original reading link](../output/pdf/undecidability.pdf). The last matches the reviewed worker PDF, including all 16 inspected pages.

I checked the internal PDF destinations and resolved the revision-pinned file and line references. The three papers point to 12, 37 and 19 Lean declarations respectively. All 68 destinations name declarations present in the integrated tree. The worker revisions remain reachable through the merge history.

| File | SHA-256 |
| --- | --- |
| [First](../output/pdf/slot-first.pdf) | `749e5b76ee2aa76fe0dd850ca4b07042ce2bbeb15b61c0ea8013c7c002cba78a` |
| [Middle](../output/pdf/one-repeat.pdf) | `e5a3227687702ba6663c777f548c1e0f81cd2205e545cd5b1797d70e6bf15be0` |
| [Last](../output/pdf/slot-last.pdf) | `a47beccd6305b85b60c58d47ec5132eb7a47e29496b024d076c4daecbfbacd6c` |
| Combined ZIP | `5acd3441d6ce0bcb54e148dbdb09a1e41e38b56263205243de8502af4a360c65` |

The last-position construction varies five copies of a test and two padding lengths together. A single iteration site in that position and identity testing on arbitrary last-position bodies remain separate questions. No minimality claim is made for these counts.
