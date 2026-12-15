# Retain timing through a prepared input and a fold

15 December 2026 · [comparison](comparison.md) · [second square](second-square-route.md).

Strengthen transport to say the pass and the walk on prepared
arguments do not cost more. Preserve their lists by the pointwise
preparation relation. Test whether the activation too can be so
transported. Use induction first on cost and then on application
size since an activation can move to its left child at zero cost.

If a fold ending at v uses any lift, follow it to its last lift.
Either the fold is a head path or the initial term is at least as
late as R(v), using preparation on the remainder after that lift.
Thus a first event with q folding back to t should be impossible,
even when there are lifts. Test the case of a maximal prefix on
R(K t) followed by a loss of one. Also isolate an actual exposure
of R(U t) from an exposure with extra neutral walks. Do not assume
that a fold is a path or that its two operand lists are identical.

When a neutral walk enters a term with a continuing fold, carry
neutrality through that fold. Distinguish the case of two consecutive
neutral walks. If the inside walk gains one on its first passage, the
outside walk should meet an earlier maximal certificate. Check what
happens when both inner gains are zero.
