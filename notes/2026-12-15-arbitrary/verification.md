# Undecidability with one repeated parameter

15 December 2026 · [Q004](../../research/questions/Q004.md) · [history and repairs](argument.md) · [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7745400632). All local Lean names below have namespace `FrontierResearch.SingleArbitrary1215`. This directory is self-contained relative to the pinned [formal tree](../../formal) at `405667948b412eff2b47aa932121d13c85cb9853`. It does not import the earlier linked-pass branch.

**Negative answer to Q004.** With K fixed and two singleton positions in a proper ternary body there is no total decision procedure for closed β-completeness. The middle slot already suffices. One fixed syntactic block, repeated a variable number of times, encodes halting. The same inputs show that even representing λx.x is undecidable.

[Paper](../../output/pdf/one-repeat.pdf) · [LaTeX](../../paper/one-repeat.tex) · [Standalone sources](../../output/TLCA-6-LaTeX.zip) · [Decision proof](../../formal/FrontierResearch/SingleArbitrary1215Decision.lean) · [Indexed family](../../formal/FrontierResearch/SingleArbitrary1215Index.lean) · [Identity proof](../../formal/FrontierResearch/SingleArbitrary1215OneTarget.lean) · [Review](../../reviews/2026-12-15-arbitrary.md)

**Scoped verification passed.** From a clean extraction of [`e940030`](https://github.com/mhenglein/TLCA-6-basis-decision/tree/e940030b9412366972104ab448f3c306c49c0cf6), the [one-command check](#standalone-scoped-check) built 31 new and 155 imported Lean modules with one thread. All 242 theorem axiom lists matched. The [log](../../results/arbitrary-verification.txt) includes the source manifest hash, controls and fresh kernel replay. The only reported dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. This check is separate from the central project audit. The proof modules, checker and axiom lists are unchanged from that revision.

The proof gives a concrete transformation on finite machines and words. Computability on ordinary string encodings and completeness for computably enumerable sets are paper arguments. The formal impossibility statements use a direct diagonal. No claim is made for βη, for a fixed count, or separately for a specified first or last repeated binder. The [key](../../formal/FrontierResearch/SingleArbitrary1215Syntax.lean#L51) in the body contains t t. Its two occurrences of t would require one finite simple type to equal a function type with itself as domain. Thus this family lies outside the decidable subclass in [C060](../../research/claims/C060.md) and does not settle [Q005](../../research/questions/Q005.md).

## Forcing the program result

Given **any** closed SK source m, [Syntax](../../formal/FrontierResearch/SingleArbitrary1215Syntax.lean) supplies the proper body and the input. [Promise](../../formal/FrontierResearch/SingleArbitrary1215Promise.lean) proves one occurrence in the first and third slots and at least two in the second, by counting leaves of the expanded application tree. [Force](../../formal/FrontierResearch/SingleArbitrary1215Force.lean) proves `forced`. If the input is complete, the specific encoded test at the literal input rules is β-convertible to K. Here the free-name context has size two as in the imported [raw semantics](../../formal/FrontierResearch/SingleTrace.lean). No free name occurs in the test after instantiating both rule terms.

The Lean proof uses [Walk](../../formal/FrontierResearch/SingleFollow.lean) to track the selected input rather than introducing a new marked evaluator. [Entry](../../formal/FrontierResearch/SingleArbitrary1215Walk.lean) minimizes over all third-slot walks ending at their selected argument with empty stack. The argument can be *any* tree reducing to X at the head. Earlier terms and the stack can even contain X. The source condition follows from a representative of λx.x. [Identity](../../formal/FrontierResearch/SingleArbitrary1215Identity.lean) isolates this weaker hypothesis. A two-argument partial U would supply a strictly shorter entry. A one-argument partial U would apply the name. In the tests k x k and p v g, a bare U in operator position would [loop](../../formal/FrontierResearch/SingleArbitrary1215Heads.lean). The [three tests](../../formal/FrontierResearch/SingleArbitrary1215Gate.lean) therefore give actual paths to K, U, K in the tagged syntax. The full [receiver lemma](../../formal/FrontierResearch/SingleArbitrary1215Heads.lean#L67) states the restriction on the first suffix argument explicitly. A path into each inner expression has empty stack when that expression reaches bare X. This is why the next test can use the same minimum.

The proofs use the [application relation](../../formal/FrontierResearch/SingleArbitrary1215Lift.lean), its [extension to the body](../../formal/FrontierResearch/SingleArbitrary1215LiftBody.lean) and [directed β steps](../../formal/FrontierResearch/SingleArbitrary1215Beta.lean). Checkpoint checks used one Lean 4.33.1 thread and cached base imports. `#print axioms` reports propext and Quot.sound for `promised`, and those two plus Classical.choice for `forced`. The original version used p v p. Replacing its second p by g preserves the loop because g has already exposed U. The [literal controls](../../results/arbitrary-controls.txt) and independent Lean counts on the new version give 8,935 and 11,773 copies of the middle binder for zero and one. The forcing lemma alone supplies neither the interpreter laws nor a decision lower bound. Fresh replay is a separate check.

## Decision theorem

[Decision](../../formal/FrontierResearch/SingleArbitrary1215Decision.lean) proves `middleUndecidable` and `undecidable`. [Turing.Correct](../../formal/FrontierResearch/Turing.lean) requires a terminating run on [Binary.inputBits](../../formal/FrontierResearch/Binary.lean), returning true precisely for [Complete](../../formal/FrontierResearch.lean). The latter quantifies over all closed untyped terms. No hypothesis on unpromised inputs is made. [Writer](../../formal/FrontierResearch/SingleArbitrary1215Writer.lean) constructs the required internal SK printer by a tree fold. [Separate](../../formal/FrontierResearch/SingleArbitrary1215Separate.lean) supplies the zero/one distinction on the entire two equational classes. [TriadWriter.no_machine](../../formal/FrontierResearch/TriadWriter.lean) takes these two results.

The [one-field record](../../formal/FrontierResearch/SingleArbitrary1215Single.lean) and [two-field record](../../formal/FrontierResearch/SingleArbitrary1215Record.lean) give directed β steps. [Choice](../../formal/FrontierResearch/SingleArbitrary1215Choice.lean) verifies all five selector arms. The [interpreter](../../formal/FrontierResearch/SingleArbitrary1215Interpreter.lean) reduces the application code to the dispatcher with the translated operator at the head. Its K and S laws each start with a head contraction. [Translate](../../formal/FrontierResearch/SingleArbitrary1215Translate.lean) proves preservation of equational combinatory logic and both numeral laws. [Negative](../../formal/FrontierResearch/SingleArbitrary1215Negative.lean) distinguishes the result of the one test from K. For zero, [Compose](../../formal/FrontierResearch/SingleArbitrary1215Compose.lean) and [Separate](../../formal/FrontierResearch/SingleArbitrary1215Separate.lean) build the two witnesses of [SingleUniform.two_tests](../../formal/FrontierResearch/SingleUniform.lean) explicitly. These are actual weakenings of trees from before the last binder.

At this checkpoint all these modules compiled with one Lean thread from cached base imports. The named `#print axioms` readback of `undecidable` and `negative` gave propext, Classical.choice and Quot.sound. For `positive` it gave propext and Quot.sound and for `writer` only propext. These checks predate the full fresh replay.

## Exact halting equivalence

[Halt](../../formal/FrontierResearch/SingleArbitrary1215Halt.lean) proves `iffHalts` for every finite deterministic machine, including every tape alphabet, and every Boolean word. `machinePromise` supplies the same multiplicity promise. `acceptsZero` proves the finer acceptance statement before rewriting the two halt instructions to return zero. `stops`, `runsForever` and `moving` check both immediate halt bits, an infinite run and moving computations.

The crucial point is the change of interpreted application. The first argument of the literal ★ is in a record. Its left context does not directly preserve a head step. `openStar` reduces ★ to `action`. In `action`, the first field of the translated operator controls the five-way choice and is at the head. [Interpreter](../../formal/FrontierResearch/SingleArbitrary1215Interpreter.lean) proves `actionLeft` by taking one genuine head step and reducing the residual copies as well. [Translate](../../formal/FrontierResearch/SingleArbitrary1215Translate.lean) performs this change once throughout the observed expression. The run comparison keeps one fixed U even as the source configuration changes. `interpretBegin` and `shorter` use [HaltRun.transition](../../formal/FrontierResearch/HaltRun.lean) and [HaltCost.decrease](../../formal/FrontierResearch/HaltCost.lean). No inference from failure to halt in a finite test is used.

## One integer

[Issue 89](https://github.com/mhenglein/TLCA-6-basis-decision/issues/89) sharpens Q004. [Index](../../formal/FrontierResearch/SingleArbitrary1215Index.lean) contains the combined statements.

* `fixedContexts` fixes the two one-hole application contexts and the seed *before* quantifying over indices or machines. The context [definition](../../formal/FrontierResearch/SingleArbitrary1215Context.lean) ensures that every extra leaf of the block is t. [Iteration](../../formal/FrontierResearch/SingleArbitrary1215Iteration.lean) gives the literal equality, including zero applications. [Count](../../formal/FrontierResearch/SingleArbitrary1215Count.lean) proves that the multiplicities are (1, 8491657 + 19836·i, 1). These constants describe this construction, with no claim of minimality.
* [Half](../../formal/FrontierResearch/SingleArbitrary1215Half.lean) and [Decode](../../formal/FrontierResearch/SingleArbitrary1215Decode.lean) use the existing SK [pairing and code](../../formal/FrontierResearch/Diagonal.lean). For a tree m and i = encode m, the fixed program applied to the Scott numeral of i is equal in combinatory logic to m applied to that numeral. [Series](../../formal/FrontierResearch/SingleArbitrary1215Series.lean) quotes this exact syntax from the index and writes the tape. It needs correctness only for indices encoding a tree. The two cases of the machine's own response each contradict separation.
* [Unary](../../formal/FrontierResearch/SingleArbitrary1215Unary.lean) proves undecidability even when a machine receives only the unary iteration index or only the unary count of t, with the family known. This says nothing about other trees of equal size. It says nothing about undecidability at any one fixed count.
* `seriesHalts` sends a machine and word to the code of K applied to the source with both halts returning zero. [Halt](../../formal/FrontierResearch/SingleArbitrary1215Halt.lean) now permits any SK source equivalent to the machine program. It derives the halting test with the fixed U of the actual input. It never infers that arbitrary source replacement preserves completeness. `bothUnbounded` proves that both answers occur at arbitrarily large indices.

All modules compiled with one thread. The exact count is checked by a calculation with ordinary addition in the kernel, without constructing an unfolded syntax tree of millions of leaves. The first versions of the count and unary-tape proofs lacked arithmetic rewrites. The final versions use the calculation for the instruction (3849) and explicit tape equations. These were proof implementation errors, with no change to the claimed counts.

## Standalone scoped check

With Python 3.12, Lean 4.33.1 and its bundled leanchecker installed, run the following from the checkout root.

```sh
python3.12 -B notes/2026-12-15-arbitrary/verify.py
```

This builds the [OneTarget](../../formal/FrontierResearch/SingleArbitrary1215OneTarget.lean) import closure in an empty temporary directory. It uses the [toolchain pin](../../formal/lean-toolchain) and one Lean thread. It checks the [axiom lists](../../results/arbitrary-axioms.txt) of every local theorem, then runs `leanchecker --fresh` on the entire target, including imports. This is replay by Lean's own kernel. The standalone modules in this directory are outside the base Lake audit until integration.

The [control script](controls.py) reconstructs the two literal rule trees for the two output numerals. It knows how to contract K and the literal ternary body. The [sample check](samples.py) compares all their binary input bits with Lean. It also reads the SK syntax emitted by Lean, checks parity and halving through 43 by an SK evaluator, checks the empty iteration and 42 blocks and counts every leaf in both expanded bodies. An early recursive Python leaf counter exceeded its recursion limit on these larger bodies. The replacement uses an explicit stack. A bounded check alone cannot prove a negative. The separate theorems `emptyIncomplete` and `exampleComplete` establish the actual verdicts.

## A single closed target

For [issue 90](https://github.com/mhenglein/TLCA-6-basis-decision/issues/90), [Identity](../../formal/FrontierResearch/SingleArbitrary1215Identity.lean) proves `identityIff` for every input of the reduction. The target is literally the closed term λx.x in [Represents](../../formal/FrontierResearch.lean). A representative gives a raw path after supplying a fresh name. Already this path forces the successful test. `testSub` and `testIff` close the change of ambient context in both directions for the same expression, including zero names. The argument uses substitution and the earlier construction of a basis, never η.

The theorem does not extend to all pairs with the multiplicity promise. For U a t x = a x (t t), U K K converts to λx.x. The pair cannot represent composition. `otherPromise`, `otherIdentity` and `otherIncomplete` check this counterexample. [OneTarget](../../formal/FrontierResearch/SingleArbitrary1215OneTarget.lean) derives `identityHalts`, the direct binary and unary-count impossibility theorems and `identityExamples`.

## Does the manuscript give the literal Lean programs?

This additional test is independent of `verify.py`. From the repository root run

```sh
python3.12 -B notes/2026-12-15-arbitrary/reconstruct.py
```

The [named-variable compiler](reconstruct.py) starts from the paper's formulas. It brackets each variable from right to left, preserving earlier compiled literals, and prints the [weights and digest](../../results/arbitrary-programs.txt). It does not read the Lean source. A leaf is K or S and a fork is @ followed by its two children in order. This test catches changes to operand order even when all counts agree.

The reference digest is SHA-256 over the following probe's five output lines in order, each ending with LF. The probe used one Lean 4.33.1 thread and the cached scope imports of the checked proof. All five trees also matched in a direct, byte-for-byte comparison of 81,020 bytes including the five line endings.

```lean
import SingleArbitrary1215Decode
open FrontierResearch FrontierResearch.SingleArbitrary1215
def literal : Diagonal.CL → String
  | .k => "K"
  | .s => "S"
  | .ap a b => "@" ++ literal a ++ literal b
#eval IO.println (literal Turing.next)
#eval IO.println (literal halve)
#eval IO.println (literal splitCode)
#eval IO.println (literal decoder)
#eval IO.println (literal universal)
```

Together with the count of the fixed outer syntax, the first and last weights give the stride and base of the progression. The proof for every index is [in Lean](../../formal/FrontierResearch/SingleArbitrary1215Count.lean). The prefix comparison only checks the five displayed finite programs.

## Source scope

Checked 15 December 2026. This supplements the [bibliography and provenance notes](../../sources/README.md). No priority claim is made.

* [Statman's statement](https://tlca.di.unito.it/opltlca/problem6.pdf), page 1, allows erasure and leaves equality implicit. The closed β convention follows the cited Barendregt text, Proposition 3.2.1, Definition 8.1.1 and Exercise 8.5.15, using the project's earlier reading in item 12. The restriction to K and a second proper rule is a subclass of the sheet's inputs.
* The sheet attributes the possibly improper normal case to Theorem 4 of [Statman, LICS 1986](https://lics.siglog.org/1986/Statman-OnTranslatingLambda.html), pp. 378–382. That is an attribution from the sheet. The proceedings listing alone does not verify the theorem's precise hypotheses.
* [Broda and Damas, JFP 1997](https://doi.org/10.1017/S0956796897002888), Corollaries 3.8 and 4.5, pp. 601 and 603, address their linear and affine targets. Theorem 5.4, p. 605, assumes a linear basis and concerns extensions for the non-erasing target. Those hypotheses do not yield a decision here.
* Searches for proper basis decision, ternary rules and identity representation, including recent preprints, gave no verified earlier proof of this precise restriction. Coverage is incomplete. The full texts of Statman's 1986 and 1993 articles and [LFCS 2022](https://doi.org/10.1007/978-3-030-93100-1_20) still need checking for priority. The [prior ternary paper](../../paper/ternary.tex) and [C035](../../research/claims/C035.md) are earlier results of this project.
