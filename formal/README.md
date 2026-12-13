# Standalone proof

With Lean 4.33.1 and Python 3.12 available, run from the repository root

```sh
python3.12 scripts/check_formal.py
```

No Mathlib or external Lake packages. The command builds the modules, compares [printed axioms](AxiomAudit.lean) with the [exact inventory](audit.json), then runs leanchecker for each module. The 46 named theorems use subsets of propext and Quot.sound.

1. [FrontierResearch](FrontierResearch.lean) defines the inputs, conversion, representation and the two-target criterion. Read Rule, Built, Conv, Complete, then criterion.
2. [Parallel](FrontierResearch/Parallel.lean) gives the common-reduct theorem for this β relation.
3. [Controls](FrontierResearch/Controls.lean) rules out the singleton identity and all inputs without a selector.

The proofs concern closed β-representation. The four-test and two-open-test reductions, the enumerator and a resolution of the decision problem are outside the formal claims.
