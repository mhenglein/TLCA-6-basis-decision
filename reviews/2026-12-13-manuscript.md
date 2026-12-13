# Review package for the sharp basis theorem

13 December 2026. [Reviewed manuscript](https://github.com/mhenglein/TLCA-6-basis-decision/blob/cafd08762f37bed268b9b2e3be9386c8dd3f7908/output/pdf/ternary.pdf) · [Reviewed source](https://github.com/mhenglein/TLCA-6-basis-decision/blob/cafd08762f37bed268b9b2e3be9386c8dd3f7908/paper/ternary.tex) · [Proof guide](../formal/README.md) · [Issue 70](https://github.com/mhenglein/TLCA-6-basis-decision/issues/70).

The page counts and hashes below refer to the version at [cafd087](https://github.com/mhenglein/TLCA-6-basis-decision/commit/cafd08762f37bed268b9b2e3be9386c8dd3f7908). See the [journal edition](2026-12-13-journal.md) for the current files and checks.

This package covers the closed β claim with fixed K and one ternary proper combinator. Follow-up restrictions are separate. The [tagged version](https://github.com/mhenglein/TLCA-6-basis-decision/blob/v1.1.0/output/pdf/ternary.pdf) also describes the auxiliary three-rule result. Neither version has external peer review.

## Independent paper reconstruction

A fresh Codex reader for [issue 72](https://github.com/mhenglein/TLCA-6-basis-decision/issues/72) read the LaTeX alone before any access to the formalization or other reviews. The initial draft had SHA-256 `80e5fe07656611fa91f489dce445ed91652ea999371a5edeaf4e44edeb94b676`. The reader reconstructed the eleven erasures, both settings of the switch, four commands, five states, forward machine simulation, shortest path, marked termination and binary record proof. An initial suspicion of a missing outer application in the state definition disappeared on rereading the display.

The reader withheld a readiness recommendation until six points were made explicit. The [revised argument](https://github.com/mhenglein/TLCA-6-basis-decision/commit/bc2adfffa59969f92ea92b260d64a05a9700faa8) addresses them all.

1. Protection now has an induction accounting for every substituted copy, including copies in suffix operands and fillings that expose f with one operand.
2. The cancellation step factors a block into one outside and one inside copy around six copies on each side. Substitution removes all fourteen.
3. Iteration adds the same operand count on each replay. Section 6 derives d + 7q = 6 and compares the length of the substituted checker with the new generic path before any work on the delay.
4. The arity proof distinguishes the raw witness from its target. It displays the two external tests and explains why bare projection tags record nothing.
5. The length proof gives the induction bound after each parallel step. Appending the interpreted operands and markers preserves the initial head redex of a machine transition.
6. The diagonal machine now has a separate name and receives the string encoding its own finite table.

On rereading the revision the reader found no remaining mathematical blocker. The remaining suggestion was to exhibit the selected operand in two uses of replay. The [final text](https://github.com/mhenglein/TLCA-6-basis-decision/commit/b942eb5b17f5ed3cec4c72f5a7cbb5f495bf416d) shows both substitutions explicitly. The integrator checked those two changes and inspected the affected pages again.

## Independent statement and dependency check

A separate Codex reader for [issue 71](https://github.com/mhenglein/TLCA-6-basis-decision/issues/71) read the [original question](https://tlca.di.unito.it/opltlca/problem6.pdf) and the proof at [3047712](https://github.com/mhenglein/TLCA-6-basis-decision/commit/30477125d45bca30eafad812bde9e37393d9abf4). The reader reported no mathematical blocker under closed β-conversion. The review included the following points.

- [Minimum.two](../formal/FrontierResearch/Minimum.lean#L51) forces distinct rules by contrasting a leaf and a fork. [BinaryBridge.incomplete](../formal/FrontierResearch/BinaryBridge.lean#L188) uses the same raw tree for both external projections. Neither imposes a size or time limit on representatives.
- [Packed.with_K](../formal/FrontierResearch/Packed.lean#L80) accepts a hypothetical machine correct on every encoded ternary body paired with K. The proof reaches the internal diagonal through the binary writer. Malformed strings are unconstrained.
- [Halting.iff_halts](../formal/FrontierResearch/Halting.lean#L51) uses the erasure of the answer bit in both directions. The converse uses the recovered implementation and the strictly decreasing path to a name. The reader also traced the controls for both bits, movement, an infinite run, S and K, identity and the empty set.

The reader requested explicit limits. The sheet leaves equality implicit. The proof uses no η. An equivalence alone needs a halting argument to imply undecidability. The manuscript now gives a direct diagonal and distinguishes this from the formal machine obstruction. Encoding machine tables, changing lists to sets and recognizing positive instances by enumeration remain ordinary mathematics.

## Reproduction

The [fresh source run](../results/manuscript.json) at [3bf4bc9](https://github.com/mhenglein/TLCA-6-basis-decision/commit/3bf4bc9a38cdf47aad1131f361f1286868f493e7) used Python 3.12.5, Lean 4.33.1 and two Lean worker threads. It passed 35 tests, the eight registered experiment checks and [kernel replay](../results/manuscript-formal.txt) of all 56 modules. The audit matched [740 declarations](../results/sharp-axioms.txt) with only subsets of `propext` and `Quot.sound`. At that revision the Lean source and audit inventory match v1.1.0. The [current replay](../results/block.json) also covers [thirteen additional declarations](../formal/FrontierResearch/LastBlock.lean) in a separate research module. No manuscript theorem depends on them. The check uses installed tools in a clean source checkout.

Run the following in a clean checkout, choosing a new path for the receipt.

```sh
LEAN_NUM_THREADS=2 python3.12 scripts/reproduce.py --formal --output ../TLCA-6-replay
SOURCE_DATE_EPOCH=1797120000 tectonic --outdir output/pdf paper/ternary.tex
git diff --exit-code -- output/pdf/ternary.pdf
```

Tectonic 0.17.0 rebuilt the final 11-page PDF from a clean archive using cached dependencies. The bytes matched, with SHA-256 `49f7bd315adcdf11bcd0b52b8de1cca18b3afc4c03864eb29b5d0cbfb0b58fdf`. The source hash is `8434ac941f0af4c0722b2d5ea832df6a9d64c99313dfea5cc89ff6406e8cd94f`. All pages were inspected. The 12 linked Lean lines name the intended theorems at the pinned source revision. The four DOIs were checked against Crossref and both direct reference URLs responded. No proof file changed during the paper revisions. The [scoreboard PDF](../output/pdf/undecidability.pdf) retains its original path and contents.

## Venue and decisions before submission

[Logical Methods in Computer Science](https://lmcs.episciences.org/page/list-of-topics) is a reasonable first choice. Its topics include lambda calculus, computability and rewriting. The [author instructions](https://lmcs.episciences.org/page/authors-information) request journal formatting and require a public CoRR/arXiv preprint including TeX with at least cs.LO before submission. The [style guide](https://lmcs.episciences.org/page/authors-latex-style) governs the final copy. The current article uses the repository layout. It identifies the project lead, so it is unsuitable for a blind process without further decisions.

Before submission the human author needs to review and take responsibility for the argument, approve the byline, contribution statement, public preprint and licensing, and supply any required affiliation, contact details and identifiers. Keep the disclosure of AI research, formalization, drafting and internal checks. Verify current AI eligibility and disclosure rules before choosing a venue. The [policies reviewed](https://lmcs.episciences.org/page/policies) did not settle this specific use. Confirm the [remaining prior-work checks](../sources/README.md#academic-review-check-13-december-2026) before any priority claim. No contact with editors or reviewers, submission or preprint posting was made.
