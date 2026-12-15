# Closed tests with arbitrary residual arguments

15 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69)
· [Linked bound](answer.md) · [C054](../../research/claims/C054.md).

For the same right triple only, what are the exact consequences for
the closed test p F X … X →* F s₁ … sₘ, with n copies of X?
Here p is a pure K,U tree. As in [SingleNet](../../formal/FrontierResearch/SingleNet.lean),
there is no condition on the m residual operands.

1. Check the odd-depth leaf in z (z z). Apply
   [SingleGain.rear](../../formal/FrontierResearch/SingleGain.lean)
   and incompleteness to exclude n > m+1. This uses the old
   amplification theorem on closed probes. It must not infer
   activation on an arbitrary residual list.
2. Test whether every n ≤ m+1 occurs. Try I = U K (U K (K K)).
   Check that I f →* f for **every** raw f, by grouped steps.
   Replacing p by U p I should append one residual R(F) when
   p F already exposes F. Use K to handle the endpoint n=m+1.
   Check n=0, m=0 and n=m=0 separately.
3. At m=0 check the exact conversion and closed projection
   predicates in both directions by the grouping and exact-test
   theorems. Ensure that exposure of F with arguments never counts
   as bare F. Check fixed K with one, two or more trailing copies
   of the same triple using C083 at the correct offset.
4. Cross-check the proposed family using an independent raw head
   reducer, examine the quantified Lean statements, run the exact
   axiom audit and replay the final endpoint. A failed witness or
   interrupted run supplies no negative verdict.
