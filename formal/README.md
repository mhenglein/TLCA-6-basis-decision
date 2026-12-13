# Standalone proof

With Lean 4.33.1 and Python 3.12 available, run from the repository root

```sh
python3.12 scripts/check_formal.py
```

No Mathlib or external Lake packages. The command builds the modules, compares [printed axioms](AxiomAudit.lean) with the [exact inventory](audit.json), then runs leanchecker for each module. The 193 named theorems use subsets of propext and Quot.sound.

1. [FrontierResearch](FrontierResearch.lean) defines the inputs, conversion, representation and the two-target criterion. Read Rule, Built, Conv, Complete, then criterion.
2. [Parallel](FrontierResearch/Parallel.lean) gives the common-reduct theorem for this β relation.
3. [Controls](FrontierResearch/Controls.lean) rules out the singleton identity and all inputs without a selector.
4. [Head](FrontierResearch/Head.lean) proves weak head exposure for terms convertible to a variable with arguments. The theorem `expose` preserves the head name and argument count. The theorem `trace` recovers the head before instantiation. The proof uses a cost for parallel contraction that records variable usage as a function of the costs assigned to free variables. The bound variable in a contracted redex receives the cost of the argument.
5. [Counts](FrontierResearch/Counts.lean) checks the system of identity equations used in the exact-one reduction. The theorem `read_tests` recovers one count per index from arbitrary allowed closed terms. The theorem `write_tests` supplies solutions over I,K,T. The two controls are `empty_clause` and `single_clause`. The equivalence `tests_iff` is for the equations themselves. Guard and Encoding below link these equations to the generated basis.
6. [Cancel](FrontierResearch/Cancel.lean) proves `cancel` for arbitrary contexts in three names, including repeated holes. The theorem `wrap_iff` forces every test of one instantiated list. The theorem `strip_all` applies to any inner expression. The list here is already instantiated.
7. [Consume](FrontierResearch/Consume.lean) proves `required` from closed completeness, `composition_iff` for the open composition test, and `distinguished` when all other rules omit the last parameter or put it at the head. The older operands are literal application trees on the input rules and two free names. The next module uses this result.
8. [Guard](FrontierResearch/Guard.lean) proves `guard_iff` for the constructed rule under the helper condition and `four_iff` unconditionally for J,I,K,T. It uses actual input trees for the closed assignment, including possible occurrences of J. It handles arbitrary finite lists of tests.
9. [Encoding](FrontierResearch/Encoding.lean) proves `reduction` for the actual four-rule input and every finite list of lists. It proves the exact counts `arity` and `leaves` for J. The starting NP-completeness result and the polynomial-time writing argument are outside Lean.

The proofs concern closed β-representation. The four-test and two-open-test reductions, the enumerator and a resolution of the decision problem are outside the formal claims.
