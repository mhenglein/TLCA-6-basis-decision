# History of the proof with one repeated parameter

15 December 2026 · [Question and original route](../2026-12-15-arbitrary-route.md) · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Current paper](../../output/pdf/one-repeat.pdf) · [LaTeX](../../paper/one-repeat.tex) · [Lean and checks](verification.md)

The [first sketch](https://github.com/mhenglein/TLCA-6-basis-decision/blob/e5180e337c9f67863b3d1d5fce89b8b2b38cdff4/notes/2026-12-15-arbitrary/argument.md) used the test twice in `p v p`. The [first halting reduction](https://github.com/mhenglein/TLCA-6-basis-decision/commit/e5180e337c9f67863b3d1d5fce89b8b2b38cdff4) uses that version. Three changes matter for reading or reusing it.

1. The sketch proposed marking copies and removing unused ones. The proof instead minimises the cost of a [walk](../../formal/FrontierResearch/SingleArbitrary1215Walk.lean) to a selected third slot. Its argument can be any tree reaching the bare name. Other arguments and the starting stack can contain that name too. The empty final stack and the [nested passes](../../formal/FrontierResearch/SingleArbitrary1215Gate.lean) are essential.
2. The program uses records. A contraction inside a record is not necessarily at the head. The [directed proof](../../formal/FrontierResearch/SingleArbitrary1215Halt.lean) first opens every encoded application, then compares head lengths for one fixed ternary rule. The two numeral cases alone leave divergent programs untreated.
3. [Replacing the second p by g](https://github.com/mhenglein/TLCA-6-basis-decision/commit/14e68ed6af757dc3ec5103ed5e3742baab6ca85f) preserves the head loop. The inner pass has already forced g to the bare ternary rule. This leaves a single position for the variable program and gives the [iterated family](../../formal/FrontierResearch/SingleArbitrary1215Index.lean).

The current manuscript also shows exactly when a single identity witness suffices. See the [outside example](../../formal/FrontierResearch/SingleArbitrary1215Identity.lean) before applying the equivalence to other pairs.
