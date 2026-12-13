# Standalone proof

With Lean 4.33.1 and Python 3.12 available, run from the repository root

```sh
python3.12 scripts/check_formal.py
```

No Mathlib or external Lake packages. This builds [the module](FrontierResearch.lean), compares [the printed axioms](AxiomAudit.lean) with [the exact inventory](audit.json) and replays it using leanchecker. The function extensionality in the variable-environment identities uses Quot.sound.

Read `Rule`, `Built`, `Conv`, `Complete`, then `criterion`. The proof concerns closed β-conversion. It does not formalize an enumerator, Church-Rosser, or the decision problem's resolution.
