# Standalone proof

With Lean 4.33.1 and Python 3.12 available, run from the repository root

```sh
python3.12 scripts/check_formal.py
```

The project uses no Mathlib or external Lake packages. The command builds the modules, compares [printed axioms](AxiomAudit.lean) with the [exact inventory](audit.json), then runs leanchecker for each module. The 379 named theorems use subsets of propext and Quot.sound.

1. [FrontierResearch](FrontierResearch.lean) defines the inputs, conversion, representation and the two-target criterion. Read Rule, Built, Conv, Complete, then criterion.
2. [Parallel](FrontierResearch/Parallel.lean) gives the common-reduct theorem for this β relation.
3. [Controls](FrontierResearch/Controls.lean) rules out the singleton identity and all inputs without a selector.
4. [Head](FrontierResearch/Head.lean) proves weak head exposure for terms convertible to a variable with arguments. The theorem `expose` preserves the head name and argument count. The theorem `trace` recovers the head before instantiation. The proof uses a cost for parallel contraction that records variable usage as a function of the costs assigned to free variables. The bound variable in a contracted redex receives the cost of the argument.
5. [Counts](FrontierResearch/Counts.lean) checks the system of identity equations used in the exact-one reduction. The theorem `read_tests` recovers one count per index from arbitrary allowed closed terms. The theorem `write_tests` supplies solutions over I,K,T. The two controls are `empty_clause` and `single_clause`. The equivalence `tests_iff` is for the equations themselves. Guard and Encoding below link these equations to the generated basis.
6. [Cancel](FrontierResearch/Cancel.lean) proves `cancel` for arbitrary contexts in three names, including repeated holes. The theorem `wrap_iff` forces every test of one instantiated list. The theorem `strip_all` applies to any inner expression. The list here is already instantiated.
7. [Consume](FrontierResearch/Consume.lean) proves `required` from closed completeness, `composition_iff` for the open composition test, and `distinguished` when all other rules omit the last parameter or put it at the head. The older operands are literal application trees on the input rules and two free names. The next module uses this result.
8. [Guard](FrontierResearch/Guard.lean) proves `guard_iff` for the constructed rule under the helper condition and `four_iff` unconditionally for J,I,K,T. It uses actual input trees for the closed assignment, including possible occurrences of J. It handles arbitrary finite lists of tests.
9. [Encoding](FrontierResearch/Encoding.lean) proves `reduction` for the actual four-rule input and every finite list of lists. It proves the exact counts `arity` and `leaves` for J. The starting NP-completeness result and the polynomial-time writing argument are outside Lean.
10. [Timed](FrontierResearch/Timed.lean) and [Last](FrontierResearch/Last.lean) record the length of a weak head path. The first rule to take the last free name leaves a strictly shorter suffix.
11. [Amplify](FrontierResearch/Amplify.lean) proves `extract` on a wrapped list with seven copies of each test. With six arguments after the head, the inner copies contribute seven times a nonnegative count, so each contributes zero.
12. [Force](FrontierResearch/Force.lean) proves `force` by descent on head length. A use of the checking rule would produce a shorter assignment. The five copy tests then recover all earlier operands of the rule that did take the last input. The theorem gives an applied equation. It does not identify partially applied terms.
13. [Tests](FrontierResearch/Tests.lean) and [Rules](FrontierResearch/Rules.lean) supply the eighteen tests and the thirteen literal rules. The proof of `recover` uses a single assignment for the projections, the six-argument operation and the last test.
14. [Machine](FrontierResearch/Machine.lean) implements the two SK equations with one fixed marker after each operand. [Diagonal](FrontierResearch/Diagonal.lean) checks preservation of equational combinatory logic (CL), both numeral outcomes and a surjection from the natural numbers onto SK trees.
15. [Verdict](FrontierResearch/Verdict.lean) gives the actual input. `zero` proves completeness and `one` proves incompleteness on the two promised outputs. `undecidable` excludes a CL characteristic function on a computably indexed family. [Numerals](FrontierResearch/Numerals.lean) allows different choices of the composition term. The paper invokes the classical [representability theorem](../sources/README.md) to apply this version to general algorithms.

## Direct Turing proof

Lean also proves the conclusion on ordinary binary input without invoking that representability theorem. The four modules below start from `Verdict.separates`, bypass the natural number enumeration and supply the complete computation argument.

1. [Bracket](FrontierResearch/Bracket.lean) implements abstraction for open SK trees. The `beta` lemma checks substitution. There is no extensionality rule.
2. [Quotation](FrontierResearch/Quotation.lean) encodes the three constructors K, S and application by a structural fold. If `Q(m)` encodes the syntax of `m`, a fixed tree takes `Q(m)` to `Q(Q(m))`. It never has to recover syntax from a value. Given a classifier on syntax, form a tree A which, on `Q(x)`, classifies the input for `x Q(x)`. Then `A Q(A)` has the opposite answer to the one it returns. See `diagonal`.
3. [Binary](FrontierResearch/Binary.lean) writes a natural number as that many ones followed by zero. A variable is a zero followed by its index, starting at zero for the innermost binder. An application is a one and the two bodies. A rule is its arity followed by its body. A list is zero for empty, or one, a rule and the rest. For example, K has arity two and variable one. It encodes as `110 0 10`. The singleton list encodes as `1 110 0 10 0`. Spaces are for reading only. `list_prefix` proves unique decoding even with an arbitrary suffix. `writer` constructs an SK expression for the entire encoding under substitutions, including all copies. Its concatenation tree flattens to individual bits before the machine starts.
4. [Turing](FrontierResearch/Turing.lean) permits arbitrary finite control and tape alphabets. The tape is infinite in both directions, with the head at the first input bit. The machine can halt with either answer, or write a symbol and move left or right. Empty lists of stored cells read as blank. Disjoint codes for zero, one and blank are allowed. Even a machine that identifies symbols is covered. `simulate` checks every finite halting run by induction. `restricted` rules out a classifier even for thirteen distinct rules of arity at most fifteen. `undecidable` rules out a machine that halts correctly on all valid inputs. Its behavior on malformed words is unrestricted.

The first-bit control moves left onto a blank and returns to the input. It answers correctly on the empty list and on [S,K]. The guard construction has its own positive and negative controls in `Verdict`. The direct proof uses no bound on program or witness size, no bound on running time and no syntax oracle.

The main results concern closed β-representation. Separate ordinary results on the four-test and two-open-test variants are outside this formal proof.
