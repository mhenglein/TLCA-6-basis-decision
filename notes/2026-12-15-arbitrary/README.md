# One repeated parameter is enough

**There is no algorithm that always decides completeness.** Fix K = λa b.a. Give it one more rule U = λa t x.M, where M is an application tree. Require a and x to appear once each. Let t appear any number of times. Even deciding whether the pair can express λx.x is impossible.

[Read the paper](../../output/pdf/one-repeat.pdf) · [Edit the LaTeX](../../paper/one-repeat.tex) · [Download all article sources](../../output/TLCA-6-LaTeX.zip) · [Internal review](../../reviews/2026-12-15-arbitrary.md)

The target consists of all closed untyped lambda terms, including terms without normal forms. The equality is β-conversion, including inside abstractions. No η rule is used.

## What changes with the input

Start with a fixed tree. Replace one marked position by a fixed block wrapped around a seed i times. Only the middle parameter occurs in the block or seed. It appears exactly 8,491,657 + 19,836i times in the whole body. The construction maps a machine and input to an index i. The pair is complete exactly when that machine halts. On this family the same equivalence holds for the closed identity alone.

| Index i | Middle occurrences | Represents λx.x | Complete |
| --- | ---: | --- | --- |
| 0 | 8,491,657 | No | No |
| 42 | 9,324,769 | Yes | Yes |

These are [proved examples](../../formal/FrontierResearch/SingleArbitrary1215Examples.lean). Counts do not classify arbitrary trees. Outside this family, [U a t x = a x (t t)](../../formal/FrontierResearch/SingleArbitrary1215Identity.lean) represents the identity with K but is incomplete.

## Check the proof

With Python 3.12 and the [pinned Lean toolchain](../../formal/lean-toolchain), run this from the repository root.

```sh
python3.12 -B notes/2026-12-15-arbitrary/verify.py
```

The [checker](verify.py) builds in an empty directory and uses one Lean thread. It compares the [axioms](../../results/arbitrary-axioms.txt), runs literal examples and replays the kernel. See the [log](../../results/arbitrary-verification.txt) and the [proof map and limits](verification.md). An [additional check](reconstruct.py) rebuilds the five fixed programs from the paper and checks their syntax against a Lean printout.

| Question | Lean source |
| --- | --- |
| Can an algorithm handle any two singleton positions? | [Decision](../../formal/FrontierResearch/SingleArbitrary1215Decision.lean) |
| What forces a successful computation? | [Gate](../../formal/FrontierResearch/SingleArbitrary1215Gate.lean) and [Force](../../formal/FrontierResearch/SingleArbitrary1215Force.lean) |
| Why does success suffice? | [Separate](../../formal/FrontierResearch/SingleArbitrary1215Separate.lean) |
| Where is nontermination handled? | [Halt](../../formal/FrontierResearch/SingleArbitrary1215Halt.lean) |
| Why do fixed contexts and one count suffice? | [Index](../../formal/FrontierResearch/SingleArbitrary1215Index.lean) and [Unary](../../formal/FrontierResearch/SingleArbitrary1215Unary.lean) |
| Can the target be fixed to the identity? | [Identity](../../formal/FrontierResearch/SingleArbitrary1215Identity.lean) and [OneTarget](../../formal/FrontierResearch/SingleArbitrary1215OneTarget.lean) |

This answers [Q004](../../research/questions/Q004.md) because the middle slot alone gives a hard subclass. A restriction to just the first or just the last slot is a separate question. See the [research route](../2026-12-15-arbitrary-route.md) and [repairs to the initial sketch](argument.md).
