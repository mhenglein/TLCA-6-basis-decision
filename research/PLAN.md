# Research plan

## Current outcome

13 December 2026. The [paper](../output/pdf/ternary.pdf) proves undecidability for K and one ternary proper rule under closed β. The [proof guide](../formal/README.md) and [review](../reviews/2026-12-13-sharp.md) state the formal scope. No mathematical step remains for the decision problem under this convention. Further bibliographic work concerns Statman’s texts unavailable in full. No priority claim relies on absence of a search result.

15 December 2026. The [three-position comparison](../README.md#what-if-only-one-argument-repeats) and [integrated checks](../reviews/2026-12-15-positions.md) extend the result to each prescribed position. Maintain the [editable sources](../paper/README.md), matching PDFs, shared proof inventory and source package together.

## Current tasks

- [Review manuscript](https://github.com/mhenglein/TLCA-6-basis-decision/issues/70). Keep the direct halting proof and both bounds self-contained. Retain [separate proof and definition reviews](../reviews/2026-12-13-manuscript.md), reproducible checks and the original scoreboard link. External submission and preprint publication are separate decisions.
- [One repeated parameter](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69). [Q004](questions/Q004.md) is settled separately for the [first](claims/C099.md), [middle](claims/C096.md) and [last](claims/C100.md) arguments. [C101](claims/C101.md) settles the general gain search. The identity on arbitrary last-position rules and smaller constructions remain separate questions.
- [Q005](questions/Q005.md) concerns individual simple types without the two-singleton restriction. [C038](claims/C038.md) and [C040](claims/C040.md) cover restrictions on that intersection. [Q006](questions/Q006.md) concerns βη. [C039](claims/C039.md) explains why the conclusions for β alone cannot simply be transferred.

## Results in research order

1. [C025](claims/C025.md) and [C026](claims/C026.md) answer the original problem, including the Turing statement on explicit binary inputs.
2. [C028](claims/C028.md) uses three rules of arity at most five. [C029](claims/C029.md) reaches two rules, the [minimum](claims/C030.md).
3. [C031](claims/C031.md) bounds each arity by three. [C032](claims/C032.md) checks Legrand’s lower bound in closed β. [C033](claims/C033.md) realizes both minima together.
4. [C034](claims/C034.md) checks a direct halting equivalence at those bounds. This complements [C027](claims/C027.md), which gives a separate mathematical proof of the classification.

Follow [issue 67](https://github.com/mhenglein/TLCA-6-basis-decision/issues/67) for the combined evidence and final public file checks. Retain all earlier research records and the original public PDF path.

## Publication requirement

[Issue 84](https://github.com/mhenglein/TLCA-6-basis-decision/issues/84) applies the permanent [publication standard](../AGENTS.md#publication-standard) to all five articles. Keep the [standalone package](../output/TLCA-6-LaTeX.zip), [build instructions](../paper/README.md) and [edition checks](../reviews/2026-12-13-journal.md) in sync with later revisions.

For every paper and subsequent revision, keep editable LaTeX and all required local inputs in `paper/` and a matching compiled PDF in `output/pdf/`. Link both files directly from the [README](../README.md), with a reproducible build command. Build serially from a clean checkout, inspect the pages and links, and verify the published files on the public default branch before reporting publication. Label working results, attribution and Lean scope explicitly. Publish only this project's work.

## Historical plan and tests

13 December 2026. First prove [A001](approaches/A001.md) in both directions. A proof gives a positive search and isolates the negative side. Check equality against further primary texts before claiming a solution.

- For [Q001](questions/Q001.md), begin with the last variable. Track which copies can be erased or made identical. Require a termination proof and realization of every accepting state.
- For [Q002](questions/Q002.md), start from nonhalting. Look for an invariant of arbitrary application trees before constructing a simulator. Stop a construction as soon as an unrestricted tree bypasses it.

Keep failed examples and outstanding obligations in the [index](INDEX.md). Check issues before taking a path.

## After the first check

[C003](claims/C003.md) leaves simultaneous realization of two contexts. Look for an invariant of the argument path in these two cases. Try to disprove sufficiency by constructing two incompatible uses of the same parameter. Separately [issue 7](https://github.com/mhenglein/TLCA-6-basis-decision/issues/7) covers the nonempty Lean negative control.

## After the position test

The [three-rule counterexample](claims/C005.md) satisfies both scans. A successful leaf needs to survive all the surrounding applications. Try tracking irreversible variable heads together with the path of the leaf.

## After matching blocks

[C006](claims/C006.md) rejects repeated whole words. [C007](claims/C007.md) accepts two successive nonempty blocks with I,K,T and copying. For [issue 12](https://github.com/mhenglein/TLCA-6-basis-decision/issues/12) test p q p q q. An arbitrary substitution of lambda terms for p,q can only rule a rule out or suggest a construction. A positive proof must build the arguments from the input.

## After the longest-run test

[C008](claims/C008.md) handles p q p q q. Try p p q p q, where the two q runs tie. Separately, [issue 13](https://github.com/mhenglein/TLCA-6-basis-decision/issues/13) uses the cancellation lemma to force several identity equations in one rule.

## After the lower bound

[C009](claims/C009.md) can force many shared tests. [C011](claims/C011.md) encodes exact-one constraints, which still have a finite search. Test whether a family of forced equations can compare two arbitrary argument counts. A shared right inverse fails as a comparator by the example in [Q002](questions/Q002.md). In Lean, next prove the matched-context cancellation lemma by tracing the head before substitution and the spine after it.

## After the projection tables and cancellation proof

[C012](claims/C012.md) handles one unknown on prescribed projection rows. [Q002](questions/Q002.md) needs tests that force a non-projection, or a proof that a proposed instruction admits a simpler assignment. First test the two probes U z I = z and U (z z) (K z) = z on the flip and on the alternative λa b.b (b a). Check every additional probe against the required positive realizer.

[C013](claims/C013.md) now checks the instantiated contexts. The next formal step is to extract a whole last-argument consumption from the head path on an arbitrary tree of rules.

[C014](claims/C014.md) handles a tied final run. For [Q001](questions/Q001.md), investigate constraints retained after deleting matching ends. Test p q q p p q with the remaining q p constrained by p q acting as identity.

## After finite identity tests

[C015](claims/C015.md) rules out unique specification of a non-projection in the proposed test language. For [Q002](questions/Q002.md), isolate the exact head behavior used in a candidate simulation. Test whether every successful assignment has it on all reachable states. Alternatively, for [Q001](questions/Q001.md) decide whether the two remaining context tests admit a finite search bound even with nested unknowns. Neither obligation is discharged by the non-uniqueness argument.

## After fixed arities

[C016](claims/C016.md) resolves nested fixed-arity equations. For [Q002](questions/Q002.md), study an operation used both as a value and as a function. The proposed marker translation can change the answer on four equations. Preserve the relation between these uses. Check joint assignments over actual input rules even if arbitrary lambda solutions can be decided.

[C017](claims/C017.md) excludes the proposed change to guarding the flip. For mixed arities, first try a variable used at just two consecutive arities, including zero and one. Check any rule for sharing information between the two uses against the four-equation counterexample in C016. A solution of the general equation problem would still require the separate step of constructing witnesses over the actual proper input.

## After bare values

[C018](claims/C018.md) covers arities zero and one for the same operation, and in fact zero and any one positive arity. Next try one and two. A partial projection may already hold the argument it will return. Test any proposal against its exact number of ignored operands. A bare value that sends arguments can reveal its identity, but two occurrences of the same partial function still have to agree wherever their behavior is forced.

The [one- and two-argument control](questions/Q002.md) forces U to supply one and two arguments at once. Try recording two kinds of shortened calls. If the selected argument has already arrived, count how many later arguments must be supplied before it emerges. If it has yet to arrive, try a version of C018's test that also recovers the stored early arguments. Any finite summary must justify reuse on every occurrence and build a common closed assignment.

[Issue 25](https://github.com/mhenglein/TLCA-6-basis-decision/issues/25) gives a proposed test for the case where every shorter use is missing the selected argument. This is a condition on candidate solutions, not a rejection criterion for unrestricted inputs.

## Calls made in stages

[C019](claims/C019.md) supplies the requested early-argument test. The next case includes K z, whose first operand is already determined. Try counting pending arguments through a constructor D(t) = K t. For the translation, try a single final identity marker at each operation node. Marking every application can double the number of arguments sent to a waiting value.

## After counting erasers

[C020](claims/C020.md) keeps raw argument counts by using a marked implementation of ordinary application. A full call can act on the first operand it selected by sending it an expression in the other operands. At one argument this expression may still depend on a missing second argument. First isolate one such binary G with all other symbols of fixed arity. Test whether any finite procedure for G a knows when a surrounding call has supplied too few arguments, and whether the same argument payload can be realized at every occurrence. Test full and partial self-use before extending to several names.

For the connection to proper inputs, [issue 29](https://github.com/mhenglein/TLCA-6-basis-decision/issues/29) concerns the rule that first consumes the last free name in the composition test.

## After the checked lower bound

[C021](claims/C021.md), [C022](claims/C022.md) and [C023](claims/C023.md) discharge the formal steps above through the four-rule reduction. Neither unused parameters nor repeated variables can change the first-consumption invariant. The size formula concerns generated inputs, not successful witnesses.

For [Q002](questions/Q002.md), consider a single binary G used also at one argument. If its head first exposes the first operand on two inputs, that operand can receive an expression in the second input. Test an operation with a constant message, one returning the second operand as its message, and one whose first input is already exposed at one argument. A candidate contraction must explain whether a later operand is used in a message or remains as an excess argument. For [Q001](questions/Q001.md) the separate question is how to enforce tree membership in these simultaneous tests.

## A returned occurrence

[C024](claims/C024.md) supplies both the forced computed argument and an obstruction to implementing it over the raw checking input. A test can return an occurrence of z other than the final one. Try following the occurrence that actually wins, closing the unused occurrences with K, then applying the same descent at the last group that takes it. Check what survives when that group also takes other copies or receives excess arguments. Neither the general decision question nor the marked translation for arbitrary partial calls follows from the restriction.

## Checking the diagonal argument

[C025](claims/C025.md) proposes a full negative answer. First prove extraction for a target with six arguments by repeating **each** row seven times. Retain the strict length decrease when replacing a discarded assignment with a new one. Check the exact proper rule, every projection and both directions of the translation. Prove the two marked laws at arbitrary operand terms, then the contradiction on the index of a putative decider. Verify the source of numeral representability and distinguish ordinary computability theory from the kernel-checked statements. Run a clean replay and commission a fresh reading of the paper before calling the solution verified.

## Verification of the decision result

The proposed sevenfold repetition, strict descent and applied laws all worked. See the [combined replay](../results/verdict.json). The first diagonal uses CL numeral representability in ordinary mathematics. For a direct machine proof, [issue 46](https://github.com/mhenglein/TLCA-6-basis-decision/issues/46) instead used quotation of SK syntax and a binary input writer. [Issue 47](https://github.com/mhenglein/TLCA-6-basis-decision/issues/47) simulated a Turing machine on those strings. Both proofs start with the same two output cases. Neither assumes any behavior for divergent programs.

## A direct halting corollary

[Issue 49](https://github.com/mhenglein/TLCA-6-basis-decision/issues/49) also resolves [Q002](questions/Q002.md) in ordinary mathematics. Interleave recognition of a given input with a search for a certificate for the generated set. On a single fixed program index, the certificate cannot finish first. [C027](claims/C027.md) gives the resulting many-one classification. The direct Turing proof does not depend on this corollary.
