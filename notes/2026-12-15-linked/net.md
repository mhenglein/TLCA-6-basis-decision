# Exactly how many operands can a closed program remove?

15 December 2026 · [Main obstruction](answer.md) · [Plan](net-route.md)
· [Lean](../../formal/FrontierResearch/SingleLinked1215Net.lean) · [Controls](net.py)
· [Verification](README.md#scoped-verification).

Fix K a b → a, U a b z → b (a z) (z (z z)), and distinct inert
names F and X. Application associates to the left. A program D is a
finite tree on K and U alone. The observed applications contain free
names, but D is closed. A raw term is a tree over K, U, F, X.

**Theorem.** For any natural numbers n,m the following are equivalent.

1. There exist D and m raw terms sᵢ such that D F followed by n copies
   of X reduces by grouped head steps to F s₁ … sₘ.
2. There exist D and m terms tᵢ such that D F followed by n copies
   of X is β-convertible to F t₁ … tₘ. Here tᵢ can be arbitrary
   λ-terms in the two-name context.
3. n ≤ m+1.

Thus the maximum net removal is one. The test specifies the number
of residual operands, not their values. It makes no promise that
one can prescribe the sᵢ or tᵢ. It allows zero inputs and zero
residuals. F X has one residual and is different from bare F.

## Proof

**Necessity.** Write R(t) = t (t t). By
[C054](../../research/claims/C054.md), for the family
b (a z) T[z] the [criterion](../../formal/FrontierResearch/SingleGain.lean)
requires both an odd-depth leaf of T and a closed probe
with n − m > 1. Here a probe is exactly the grouped test in 1.
Together these conditions are sufficient for completeness under
closed β.
The root of R(z) has its left leaf at depth one. Thus a probe
saving at least two operands would give a basis. This contradicts
[the linked-pass exclusion](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean).
Consequently n ≤ m+1.

This argument uses an existing theorem about *closed* probes.
A residual list need not permit activation to a bare name.
The bound on activated passes alone would not justify treating
an arbitrary residual list as active.

**Sufficiency.** If n = m+1, take D = K. The first X is erased
and the remaining m copies stay on F. Otherwise n ≤ m. Put

    I = U K (U K (K K)),       P₀ = I,       Pⱼ₊₁ = U Pⱼ I.

For every raw t the following five grouped steps return t.

    I t → U K (K K) (K t) R(t)
        → (K K) (K (K t)) R(K t) R(t)
        → K R(K t) R(t)
        → R(K t)
        → t.

Now Pⱼ₊₁ F → I (Pⱼ F) R(F) →* Pⱼ F R(F).
Induction gives Pⱼ F →* F followed by j copies of R(F).
Appending the n original X's preserves every head step.
Taking j = m − n gives exactly m operands. This proves 1
if and only if 3.

**Conversion.** The equivalence of 1 and 2 works for every ternary
row with K. A grouped path gives a β-conversion with the same head
and number of operands. Conversely,
[head exposure](../../formal/FrontierResearch/Head.lean) gives
a head reduction to a term with the specified head F and arity m.
[Grouping](../../formal/FrontierResearch/SingleTrace.lean) gives
a raw path with that head and arity. The resulting operands may
differ from the original tᵢ. This proves 1. No η rule occurs. ∎

For example, with n = 1 and m = 3 the witness is P₂.
The result is F R(F) R(F) X. With n = 2 and m = 1, K gives F X.
With n = 2 and m = 0 no program works.

## Closed projections

At m = 0 the endpoint is literally F. The theorem gives exactly
n = 0 and n = 1, witnessed by I and K. To pass from this test to
representation of a closed term, put B₀(f) = f and Bᵢ₊₁(f) = K Bᵢ(f).
The prior [exact test](../../formal/FrontierResearch/SingleProbe.lean)
proves that λf.Bₙ(f) is representable precisely when the grouped
test succeeds with m = 0. Its converse recovers actual abstractions
from the program. It does not use extensional equality. Reducing
the K's under the binders gives λf x₁ … xₙ.f. Thus exactly the
identity and the first projection of two inputs occur in this
sequence. In particular λf x y.f is missing.

Separately, with **k copies of the same triple as trailing blocks**
in b (a z) R(z) … R(z), completeness fails for every k ≥ 1.
Use this exclusion at k = 1 and [C083](../../research/claims/C083.md)
with index k−2 at k ≥ 2. The numerical probe theorem above fixes
k = 1 throughout.

## Evidence and scope

The [formal proof](../../formal/FrontierResearch/SingleLinked1215Net.lean) gives `exactNet`,
`betaProbeIff`, `exactBetaNet`, `exactTest`, `exactBetaProgram`,
`exactDepth` and `allRightTriples`. The statement of `exactDepth`
uses λf.Bₙ(f). [Sharp](../../formal/FrontierResearch/SingleLinked1215Sharp.lean) separately
checks the literal three-binder projection. The conversion of the
general displayed sequence by iterating K is an ordinary argument.

An [independent reducer](net.py) checked the exact argument lists
for 0 ≤ m ≤ 16 and 0 ≤ n ≤ m+1. All 170 witnesses passed, using
at most 101 grouped steps with a cap of 128. It also distinguished
a partially applied K and a residual X from bare F.
[Measured output](../../results/linked-net.txt) is separate from
the unbounded proof. The construction does not decide the general
[Q004](../../research/questions/Q004.md) problem.
