# Internal review of the three alternatives

15 December 2026 · continuation of
[61a3ed4](https://github.com/mhenglein/TLCA-6-basis-decision/commit/61a3ed40dedd35ced9021f5204ed2611e4b79441).

A fresh, read-only internal AI reader, `contact_read`, first reconstructed
the [argument](../notes/2026-12-15-linked/contact.md) from
[C085](../research/claims/C085.md) and the supporting prose. It then
compared that argument with the ten modules from
[Prefix](../formal/FrontierResearch/SingleLinked1215Prefix.lean) to
[Corner](../formal/FrontierResearch/SingleLinked1215Corner.lean).

The reader traced the least event to Junction or Flat and the earlier
contact to a regular pulse or a Meeting. The latter requires a left
exit, then a Corner. It found no substantive logical or budget mismatch.
It checked the shortening of a pending computation, the strict bound
on the two costs in `cornerTest`, and the conditional status of
`ThreeTests`. None of the necessary configurations proves a positive
pair. The closed implication still requires all three exclusions at
this checkpoint.

I clarified in the statement which hypotheses supply the contact
exclusion and what the exceptional cost j counts. I added this
missing review file. The reader did not run builds or tests.
I ran the separate [clean check](../notes/2026-12-15-linked/verify.py)
through `SingleLinked1215Corner`. The controls matched, 216 modules
built, the [400 axiom lists](../results/linked-axioms.txt) matched
and fresh kernel replay passed. This is internal review only.
