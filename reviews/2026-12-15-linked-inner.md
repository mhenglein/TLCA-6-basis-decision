# Internal review of the two-input argument

15 December 2026 · continuation of
[fbed518](https://github.com/mhenglein/TLCA-6-basis-decision/commit/fbed5184930b3699f623fe6fd300bca36ff5a4c6).

The independent internal AI reader `inner_read` read the
[argument](../notes/2026-12-15-linked/inner.md) first and
then reviewed the five new Lean modules, ending at
[TwoInputs](../formal/FrontierResearch/SingleLinked1215TwoInputs.lean).
It found the proof coherent for this specific inner alternative,
with no mismatch of lists in the final contradiction. It ran
no tests or builds.

The reader emphasized three qualifications. Applying a peak
requires a guard on its target. The band lemma guards the
term after the extra application. The smaller shield requires
a strict cost saving. The first two are explicit in sections
1 and 3. I narrowed the title and added the exact unit of
saving, the spine condition and the scope of the hypotheses
in the summary and section 4. The review does not cover the
remaining case in `SoleTest`.

I ran the one-thread [clean check](../notes/2026-12-15-linked/verify.py).
The controls and 528 [exact axiom lists](../results/linked-axioms.txt)
matched. The 235-module build and fresh kernel replay of
`SingleLinked1215TwoInputs` passed. The reviewed modules
were unchanged after replay. This is internal review only.
