# Research state

13 December 2026. A [candidate negative answer](research/claims/C025.md) to the [original question](research/problem.md) is under review. We work under β-conversion. [Source access](sources/README.md) is incomplete.

- [C001](research/claims/C001.md) gives the two closed witnesses. [Lean](formal/FrontierResearch.lean) checks both directions. Read the [paper](output/pdf/two-targets.pdf) and [review](reviews/2026-12-13-witness.md).
- [C002](research/claims/C002.md) and [C003](research/claims/C003.md) reduce the problem further in ordinary mathematics. It remains to decide the two open tests on inputs that pass the three syntax checks, or prove this impossible.
- [Q002](research/questions/Q002.md) records a counterexample to exposing hidden helpers as primitives.

## Current verification

The [proof draft](notes/2026-12-13-interpreter.md) uses a shortest generic computation and a list containing seven consecutive copies of each test. [Two readers](reviews/2026-12-13-interpreter.md) checked the argument and requested the clarifications now in the draft. There is no priority claim. The existing formal replay covers the lower bound. The new formal proof is in progress, starting at [issues 37](https://github.com/mhenglein/TLCA-6-basis-decision/issues/37), [38](https://github.com/mhenglein/TLCA-6-basis-decision/issues/38), [39](https://github.com/mhenglein/TLCA-6-basis-decision/issues/39) and [40](https://github.com/mhenglein/TLCA-6-basis-decision/issues/40). Earlier entries below record the state reached at their respective milestones.

## Lower bound and formal scope

[C011](research/claims/C011.md) proves NP-hardness for I,K,T plus one rule. Lean now checks the [first consumption of x](research/claims/C021.md), [both directions of simultaneous testing](research/claims/C022.md) and [the concrete reduction and its size](research/claims/C023.md). The last step uses the [count equations](research/claims/C010.md). The [paper](output/pdf/lower-bound.pdf) includes the remaining ordinary arguments about polynomial time and the starting problem. See the [independent reviews](reviews/2026-12-13-encoding.md) and the [193-theorem replay](results/encoding.json). The proposed diagonal proof builds on the checking theorem. Its additional steps still require verification.

## Tests on one unknown

[C012](research/claims/C012.md) decides finite projection tables and a corresponding family of proper inputs. [E003](experiments/records/E003.md) verifies 19,650 small tables and targeted controls. [Tronci’s undecidable system](sources/README.md) uses lambdas inside tests. [Q002](research/questions/Q002.md) explains why directly exposing the helpers fails. A next step is to force a non-projection operation using only applicative tests.

## Integration

The first combined proof snapshot is [ec7c19b](https://github.com/mhenglein/TLCA-6-basis-decision/tree/ec7c19bd1955ce8adf38f3bf2bbba313285cfdf4). See the [clean receipt](results/two-targets.json), [index](research/INDEX.md) and [issue 1](https://github.com/mhenglein/TLCA-6-basis-decision/issues/1) for integration and release. Consult the latest [issue comments](https://github.com/mhenglein/TLCA-6-basis-decision/issues) before claiming any path.

## Formal negative controls

[C004](research/claims/C004.md) checks the selector obstruction and the singleton identity in Lean. [Fresh replay](results/parallel.json) covers all 46 named theorems at [fa67fcf](https://github.com/mhenglein/TLCA-6-basis-decision/tree/fa67fcf82a767ab5ff96d86021d7350a28a7447b). See [issue 7](https://github.com/mhenglein/TLCA-6-basis-decision/issues/7) for the integration and scope release.

## Partial rejection test

[C005](research/claims/C005.md) excludes some candidates for the open composition test by inspecting the last argument. It also gives a set passing both scans that cannot realize composition. [Issue 8](https://github.com/mhenglein/TLCA-6-basis-decision/issues/8) records review and integration.

## Repeated arguments

With I,K,T given, a rule acting as p (p (q (q x))) makes a basis, while p (q (p (q x))) does not. See the [rejection proof](research/claims/C006.md), [construction](research/claims/C007.md), [replay](experiments/records/E001.md) and [review](reviews/2026-12-13-words.md). The exact problem is still open here. [Issue 12](https://github.com/mhenglein/TLCA-6-basis-decision/issues/12) asks about interleaving, including p q p q q.

[C008](research/claims/C008.md) also handles interleavings with a strictly longest final run, including p q p q q. See [E002](experiments/records/E002.md). The tied case p p q p q lies outside those tests. [C014](research/claims/C014.md) supplies a witness checked by [E004](experiments/records/E004.md). See the [combined review](reviews/2026-12-13-tables.md) and [four-experiment receipt](results/tie.json).

## Finite observations

[C015](research/claims/C015.md) rules out uniquely forcing the flip or any proper non-projection by finite identity tests on arbitrary closed assignments. This is an ordinary argument. The remaining possibility is to constrain only what a computation needs at reachable states. It is still unknown here how to enforce such behavior with proper rules.

## Nested identity equations

[C016](research/claims/C016.md) gives a decision algorithm for arbitrary nesting with one arity per unknown. The explicit equations are NP-complete. A family of finite proper bases has the same decision answers by an effective translation. [E005](experiments/records/E005.md) checks the construction. The mixed-arity counterexample in the [proof](notes/2026-12-13-transition.md) prevents turning that translation directly into an algorithm for arbitrary inputs.

The [clean replay](results/ranked.json) covers all five experiments. The [review](reviews/2026-12-13-transition.md) also covers [C017](research/claims/C017.md), which rules out an attempt to guard the flip in place of composition. Neither result changes the formal inventory. The first unhandled case for this approach is the relation between a bare symbol and its unary application.

## Bare and applied operations

[C018](research/claims/C018.md) resolves the preceding case of a bare symbol and its unary application. In fact the equation algorithm allows zero and any single positive arity per operation. A different translation now handles the earlier four-row counterexample. See [the proof](notes/2026-12-13-bare.md), [E006](experiments/records/E006.md), the [review](reviews/2026-12-13-bare.md) and the [six-experiment replay](results/bare.json). The next unsupported case has two positive arities, such as F a and F a b. Even an algorithm for arbitrary identity equations would still have to be related to arbitrary proper inputs.

## Shorter calls

[C019](research/claims/C019.md) permits many positive arities when every shorter use is still waiting for the operand that will be selected. This is a restriction on solutions. See [E007](experiments/records/E007.md) and the [counterexample](notes/2026-12-13-stages.md) to using rejection for unrestricted inputs. An already supplied selected operand still needs separate analysis.

## Counting arguments

[C020](research/claims/C020.md) permits arbitrary nested erasers and projection leaves with fixed arity for each unknown. This handles K z and K (K z) in [Q002](research/questions/Q002.md) after eliminating forced projections. The [proof](notes/2026-12-13-delays.md) also supplies proper inputs with matching answers. [E008](experiments/records/E008.md) checks the counts and the constructed lambda assignments. C019 and C020 are separate results. A partially supplied unknown that calls an operand with its own computed argument still needs a consistent treatment. The transfer from arbitrary input sets to a decidable problem also remains open.

The [review](reviews/2026-12-13-delays.md) covers both the count bound and the direct transfer. The [clean replay](results/delays.json) covers eight experiments.

## A limit on using the checking rule

[C024](research/claims/C024.md) gives six equations with a closed lambda solution and no solution over the literal checking input. The [proof](notes/2026-12-13-payload.md) works even with further proper rules that omit their final input or put it at the head. One assignment of minimum total head length would have to pass a common restriction on all rows ending with their only z. The example violates that restriction. See [review and controls](reviews/2026-12-13-payload.md). This result is ordinary mathematics. The Lean inventory is unchanged.
