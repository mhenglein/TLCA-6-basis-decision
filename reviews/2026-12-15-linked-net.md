# Review and verification of the linked-pass result

15 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69)
· [Answer](../notes/2026-12-15-linked/answer.md)
· [Exact closed probes](../notes/2026-12-15-linked/net.md)
· [Formal endpoint](../formal/FrontierResearch/SingleLinked1215Net.lean).

## What follows from the exclusion

For the fixed right triple, the [main proof](2026-12-15-linked-soft.md)
shows that the activated linked pair gains at most zero. The
[sharp example and census](2026-12-15-linked-census.md) give equality,
the missing projection and the exact finite classification. Earlier
checkpoint audits are historical. The final audit below uses the
corrected names, including `Change.erased`.

The new question is whether an arbitrary residual list changes the
closed conclusion. A pass with a continuation to bare X need not
exist for an arbitrary residual. Instead, use the reverse implication
of [SingleGain.rear](../formal/FrontierResearch/SingleGain.lean)
at the odd-depth left leaf of z (z z). A pure probe with n > m+1
would imply completeness by [C054](../research/claims/C054.md).
This contradicts the linked exclusion. The opposite direction uses
a pure family witnessing every pair n ≤ m+1. The choice of residuals
is existential.

In particular the phrase “strict gain” in [C076](../research/claims/C076.md)
needs a convention. A single activated pass and a closed test can
gain one. The two linked passes cannot gain even one **in total**
when their last selected copy supplies the bare X. Losing the origin
condition gives the K counterexample. No closed test can gain two.
These statements concern different hypotheses.

## Independent reading

The internal AI reader `linked_census` separately checked the new
proof and found no logical or semantic flaw. It confirmed the
odd-depth test in C054 and the direction of its use. It checked
n = m = 0 by the identity, n = 0 < m by the raised family, and
m = 0 with n = 1 by K. It checked exclusion when m = 0 and n > 1.
It confirmed that the residual terms are unrestricted, that the
conversion proof preserves their number, and that arity zero forces
bare F. It also checked the C083 offset. The first old case is
two copies, indexed by zero. We agree on the scope. The proof
of the open linked bound precedes the closed test, and cannot
be replaced by it. This review involved no builds, edits or
external peer review.

## Revisions and checks

Proof and executable evidence at
[c08513e413dfacddebabe5072a1507704fd6f637](https://github.com/mhenglein/TLCA-6-basis-decision/commit/c08513e413dfacddebabe5072a1507704fd6f637)
on `codex/tlca-6-linked-1215`, based on
[646f323](https://github.com/mhenglein/TLCA-6-basis-decision/commit/646f323255eb6c4f600c89e67f40d0a44353dc18).
I built the following combined tree from a clean Git archive.
`git merge-tree` left both branches in place.

* Main [4056679](https://github.com/mhenglein/TLCA-6-basis-decision/commit/405667948b412eff2b47aa932121d13c85cb9853)
* Combined Git tree `4afe37c5717597ffd74c4eebd1be0e54cdd744ee`
* Formal Git tree `7ae9cca18c98f1d2fd763a733cd4953145890e84` on both
* Python 3.12.5, Lean 4.33.1 on arm64 macOS, one Lean thread

From the repository root the scoped command is

```sh
python3.12 -B notes/2026-12-15-linked/verify.py
```

The [verifier](../notes/2026-12-15-linked/verify.py) uses a temporary
build directory. The 86-file manifest below covers 80 local Lean files,
four local Python files and the two earlier Python checks used as
references. The other Lean inputs are fixed by the formal tree.

```sh
git ls-files 'notes/2026-12-15-linked/*.lean' 'notes/2026-12-15-linked/*.py' \
  'notes/2026-12-14-single-fourth.py' 'notes/2026-12-14-single-event.py' |
  xargs shasum -a 256 | shasum -a 256
```

SHA-256 `9da33ed49fc9ef58516ccc5b45989eec1246150b3ef4b0b2eb0dc74012717f36`.

**PASS.** The combined archive built 258 modules, matched the
[origin controls](../results/linked-controls.txt), all
[1,260 verdicts](../results/linked-census.tsv) and five domain
controls, matched the [closed probes](../results/linked-net.txt),
and passed `leanchecker --fresh SingleLinked1215Net`.
A separate source count matched all 702 qualified names in the
[axiom report](../results/linked-axioms.txt). 168 theorems need
no axioms, 25 use only `propext` and 509 use only `propext` and
`Quot.sound`. No choice, native decision axiom or proof hole
occurs in those lists.

The [test](../notes/2026-12-15-linked/net.py) uses a direct stack
reducer independent of the proof. It checked all 170 admissible
pairs with m ≤ 16, including both cases at m = 0. It verified
the full residual lists and step counts. The maximum was 101
grouped calls with a limit of 128. The unbounded exclusion is a
theorem, with no inference from a timeout or a finite list.

## Integration

The worker changed only the linked notes, reviews and results.
The proof modules remain beside the scoped verifier. The integrator
owns the following shared changes.

1. Add the endpoint to the combined build and axiom audit. If
   moving the files, preserve their import order and update links.
2. Give the results permanent IDs. Cross-link [C076](../research/claims/C076.md),
   [C080](../research/claims/C080.md), [C081](../research/claims/C081.md),
   [C083](../research/claims/C083.md) and [C085](../research/claims/C085.md).
   Preserve their original evidence and the correction to the audit.
3. Reconcile [Q004](../research/questions/Q004.md), the
   [state](../STATE.md), [README](../README.md), registry and
   generated index. Retain the general question. The distinct
   [C094](../research/claims/C094.md) open example is unaffected.
4. Recheck the current combined tree before integration. Full
   repository reproduction and default-branch CI were **not run**
   by this worker. No release or manuscript is part of this handoff.
