# Internal review of the choice of occurrence

15 December 2026 · continuation of
[b122083](https://github.com/mhenglein/TLCA-6-basis-decision/commit/b12208329d7bea7cc3bcbcdb5085313983fc1b26).

An independent internal AI reader, `variable_read`, first read the
[argument](../notes/2026-12-15-linked/variable.md), then checked the
relevant declarations and [Earn](../formal/FrontierResearch/SingleRightTrack.lean).
It reconstructed the two branches. It found no error in the
cost bounds, exact output lists, preparation of the walk and pass,
propagation after one more application, exclusions of the two right
copies or simulation of the dead receiver. Its review was read-only
and did not run any checks.

The reader asked for an explicit conditional in the summary, a
reminder that the strict comparison permits different lists, and
a clear distinction between the U and K branches. I revised the
summary accordingly. The proof of the K branch is in the
[previous checkpoint](../notes/2026-12-15-linked/constant.md).
The reduction uses the smaller shield by induction.
`RemainingTest` is still a hypothesis. The final conditional
theorem does not decide either the inner choice or the surviving
first copy of the trailing triple.

I ran the one-thread [clean check](../notes/2026-12-15-linked/verify.py).
The controls matched, 230 modules built and all 502
[axiom lists](../results/linked-axioms.txt) matched. Fresh kernel
replay of `SingleLinked1215Dead` passed. I made no Lean changes
after that check. This is internal review only.
