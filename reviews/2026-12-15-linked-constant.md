# Internal review of the last unary head

15 December 2026 · continuation of
[6d7401f](https://github.com/mhenglein/TLCA-6-basis-decision/commit/6d7401fcdff2699f0dd96ad767b9fa2df9d48a25).

A fresh read-only internal AI reader, `fast_read`, assessed the
[mathematical argument](../notes/2026-12-15-linked/constant.md)
and compared the changes to the Lean statements. It reported
no cost or list mismatch in `Extra`, `Calm`, `Shield`, `Meeting`,
`Corner` or `FastU` in its bounded reading. It noted that
`AvoidU` remains an open condition.

The reader raised three objections to the example. The original
control ran three independent passes and added their costs, the
middle height was checked only through the string returned by
the original trace, and that trace reuses tags at equal positions
and heights. The last point matters if one tries to identify a
particular exposure from that string alone.

I replaced the independent runs with a
[connected control](../notes/2026-12-15-linked/controls.py).
Each pass uses a new object as its marker and earlier exposures
are expanded unmarked. The next pass receives the actual output
of the preceding one after the indicated head step. The test
checks the exact lists, both states adjoining the push and the
remaining 32 steps to bare X. It still compares the original
C085 label and cost. The prose now specifies the limit of the
label. The amended control reproduced the [same output](../results/linked-controls.txt).

The reader ran no builds or tests. I ran the separate one-thread
[clean check](../notes/2026-12-15-linked/verify.py). It built
223 modules, matched 452 exact [axiom lists](../results/linked-axioms.txt)
and passed fresh kernel replay of `SingleLinked1215Constant`.
I reran the revised Python control separately. There were no Lean
changes after replay. This is internal review only.
