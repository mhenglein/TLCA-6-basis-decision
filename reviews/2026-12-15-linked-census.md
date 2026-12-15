# Review of the missing projection and the four-copy count

15 December 2026 · [Proof sources at f5dd938](https://github.com/mhenglein/TLCA-6-basis-decision/commit/f5dd938312ec15e799aa8f9d66aa7f925dd408f6)
· [Argument](../notes/2026-12-15-linked/census.md)
· [Earlier exclusion review](2026-12-15-linked-soft.md).

## Independent reading

The independent internal AI reader `linked_census` read the four
new modules at f5dd938 without building or editing. It found no
substantive scope or linkage error.

* [Sharp](../formal/FrontierResearch/SingleLinked1215Sharp.lean)
  uses the same list for the two passes and proves activation
  inside the seed. Sharpness means equality in the zero bound.
  The open equation tests a **pure** program in the two-name
  context. The closed missing term follows by β under binders.
* [Catalogue](../formal/FrontierResearch/SingleLinked1215Catalogue.lean)
  requires both occurrence conditions to decide completeness.
  Rejecting the domain guard says nothing about a basis outside it.
* [Universe](../formal/FrontierResearch/SingleLinked1215Universe.lean)
  bounds body leaves, never program size. The cut at a fork is
  recoverable. [Tally](../formal/FrontierResearch/SingleLinked1215Tally.lean)
  proves coverage, distinctness, the length, and the two classes.
  The reader found no classical choice in these declarations.

The reader flagged the preceding 643-entry snapshot and the shared
records which still describe an open case. The scoped README now
tracks the new endpoint. The preceding review records its revision.
The shared records require integrator edits. This was an internal
reading, separate from external peer review.

## Check against the earlier result

The [saved table](../results/linked-census.tsv) records the C080
category on each line. An independent enumeration by preorder
agreed with all 1,260 executions of the Lean decision function.
It agreed with C080 on all 1,259 previously settled inputs. Only
`((b (a z)) (z (z z)))` changed from open to no. Five out-of-domain
checks passed. Changing one verdict, duplicating a line and
dropping a line each triggered a rejection in the comparison.

## Build and audit correction

I built a clean archive of the Git merge tree
`3a9c0f8a7c5fd3194804df9c9f13358973513767` from worker
`f5dd938312ec15e799aa8f9d66aa7f925dd408f6` and main
`405667948b412eff2b47aa932121d13c85cb9853`. This read-only
combination did not move either branch. Both use formal tree
`7ae9cca18c98f1d2fd763a733cd4953145890e84`.
With Python 3.12.5 and Lean 4.33.1 the scoped command built 257
modules on one thread. The controls, census and
`leanchecker --fresh SingleLinked1215Tally` passed.

A separate name-by-name check found that the old scanner stopped
at the dot in `Change.erased`. Starting with 4506cfc the report
listed the inductive `Change` instead of its lemma. Both declarations
were compiled. The report missed the lemma as an individual audit.
I fixed the [verifier](../notes/2026-12-15-linked/verify.py) to
preserve qualified names and check name order, uniqueness and module
coverage. The correction changed one line in the 687-entry report.
Neither of those declarations uses an axiom.

All 257 Lean sources matched the archive byte for byte. I reran the
corrected audit on its compiled modules and separately compared all
687 printed names with the source. 162 theorems use no axioms, 25
use only `propext` and 500 use only `propext` and `Quot.sound`.
The refactored build loop reproduced the base and final modules
byte for byte from the same dependencies. The corrected census
comparison and its three rejection tests passed.

At [df625ae](https://github.com/mhenglein/TLCA-6-basis-decision/commit/df625aefce07a63caf027b0f9edae8db3ef51be4)
the SHA-256 digest of the following 84-file manifest is `3ac8246f62686585eb5bca59034b8ef76e25ecb5a286e0e7116d414d6662c4ee`.
The formal inputs are identified by the separate tree above.

```sh
git ls-files 'notes/2026-12-15-linked/*.lean' 'notes/2026-12-15-linked/*.py' \
  'notes/2026-12-14-single-fourth.py' 'notes/2026-12-14-single-event.py' |
  xargs shasum -a 256 | shasum -a 256
python3.12 -B notes/2026-12-15-linked/verify.py
```

The count is exact only for K with one a, one b and four z leaves.
[Q004](../research/questions/Q004.md) at unrestricted multiplicity
remains open. These scoped checks do not cover the entire repository.
