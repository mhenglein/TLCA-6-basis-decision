# Internal review of the comparison

15 December 2026. Changes above
[932b4bd](https://github.com/mhenglein/TLCA-6-basis-decision/commit/932b4bdfcdd49115b36304c90143be5dda665475).
The independent AI reader `frontreread` reconstructed the
[comparison](../notes/2026-12-15-linked/comparison.md) and
[trailing-argument test](../notes/2026-12-15-linked/clock.md)
before inspecting Lean. This read-only review was separate from
the author's compilation and kernel replay. It is not external peer review.

The reader checked the five certificate rules, the strict encounter
cost, the two cases, the receiver and erasure quantifiers, and
the actual endpoint of the neutral walk. It confirmed the exclusions
for a first slot K x in a Junction and the specified head path in
Flat. It found no conflict with the declarations and stressed that
the two exclusions in
[ComparisonTest](../notes/2026-12-15-linked/SingleLinked1215Flat.lean)
remain hypotheses.

The first reading identified four possible misunderstandings,
corrected in the notes.

- The neutral walk ends at the outer output list. It starts at the
  prefix output list, which can differ.
- Flat allows a Switch with a neutral first-slot passage as well as
  a Defect.
- The minimum-cost notation in the notes stands for witness
  transformations on arbitrary lists. Early is the negation of
  `After`. The [previous note](../notes/2026-12-15-linked/second.md)
  now specifies the same convention even on dead terms.
- Existence below N excludes equality. A first event of cost N has
  no event strictly below N.

A separate exploratory suggestion tried to rule out a strict delay
of a triple relative to its own argument by liveness alone. Those
are two distinct terms. A contradiction needs the reverse comparison
or another argument. No exclusion here uses that suggestion.
