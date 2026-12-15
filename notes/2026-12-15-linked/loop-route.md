# Extension of the linked-pass route

15 December 2026 · [Q004](../../research/questions/Q004.md) ·
[claim](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7728838050)
· follows [the first two obstructions](README.md).

Test whether a square Q(t) that reaches U a R(t) can ever be live.
Replacing selected copies of t by Q(t) may expose an earlier redex,
so plain substitution through a head path is invalid. Instead allow
a set of terms generated from Q(t) by adding arbitrary operands and
by putting t in front. Call these terms F. Simulate the head path
with selected occurrences of t replaced by members of F. If the
simulation stops, its new head must already lie in F. Otherwise it
reaches a matching K or U with a continuation in F.

For soundness require a positive initial step of Q(t) to pay for every
cycle. Separate the first step from all later simulation. If a term
in F with any operands can reach X, choose one shortest such run.
Show that the matching head gives another run within F at smaller
cost, even when supplied operands can produce X. Require the U
continuation in its second slot. Check that an arbitrary third input
cannot evade it. Test the empty-stack case and a productive example
if the guessing rule is weakened. This proof would remove an infinite
family of candidates for C085. It would not alone exclude every pair.
