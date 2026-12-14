# One closed projection tests the repeated-first powers

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Lean criterion](../formal/FrontierResearch/SingleProject.lean) · [Earlier construction](2026-12-14-single-series.md)

Let m ≥ 0 and J,R ≥ 1. Write {t}ᵐ for m separate argument slots, tᴶ x for J nested unary applications, and [d]x for K nested d times around x. Fix K and

    U t b x = b {t}ᵐ (tᴶ x) {t}ᴿ.

**Theorem.** The pair is a basis for [closed untyped β](../research/problem.md) if and only if it represents the single closed term λx.[d]x with d = ⌊R/J⌋+1. This is the projection that keeps its first input and ignores the next d. The test term is a pure lambda term after expanding K. The condition requires a finite tree of the given primitives convertible to that term before application.

**Corollary.** Every J > R gives a basis, for every m. Here d = 1 and K suffices. [SingleProject.complete](../formal/FrontierResearch/SingleProject.lean) also proves this directly.

When J ≤ R the theorem still requires a representation test. The [odd-prefix](2026-12-14-single-odd.md) and [even-prefix](2026-12-14-single-even.md) constructions solve it for J = R = 1 at all positive m. The [full construction](2026-12-14-single-powers.md) solves the remaining cases and [C060](../research/claims/C060.md) verifies the classification in Lean. In particular a conditional check using the projection as an extra primitive proves nothing about its availability. The opposite binder order is excluded by [SinglePrefix](../formal/FrontierResearch/SinglePrefix.lean). The [ordinary simple-type grammar](2026-12-13-simple.md), together with [the other exclusions](2026-12-14-single.md), reduces all the surviving earlier-repeat cases under that typing promise to this family. The grammar is outside the Lean statements.

## Producing the required projection depths

Necessity follows from completeness. For sufficiency define V(a,b) = U a ([m]b). Then

    V(a,b) x → b (aᴶ x) {a}ᴿ.
    U z ([m+R]a) w → a z.

[SingleMany](../formal/FrontierResearch/SingleMany.lean) counts the R trailing arguments as r+1. Call E_s a tree with E_s x =β [s]x on arbitrary terms x. The assumed closed representative supplies E_d by β and substitution, and K supplies E₁. This is the direction from a closed witness to its action. It does not require reflection of equations on fresh operands. See [SingleDepth](../formal/FrontierResearch/SingleDepth.lean).

Whenever depths d,s are available, V(E_d,E_s) gives depth Jd+s−R if that is nonnegative. Thus we have an upward shift Jd−R > 0.

For R ≥ 2 we also have two downward shifts, each usable when it leaves a nonnegative depth. They are S and S+1, where

    S = J(m+R−2)+R.

Here is the argument behind [SingleSurplus](../formal/FrontierResearch/SingleSurplus.lean). Fix a selector p and put H_i = Uⁱ x. To put a desired a first in the list produced by U q h z, use q = a if m > 0 and q = K a otherwise. In the second case qᴶ z gives a since J ≥ 1. Write q = prepare(a). Define

    a₀     = prepare(p)
    aᵢ₊₁   = prepare([m+R](U aᵢ))
    B(p)   = V(U,U a_{J−1}).

In B(p) x the head H_J receives m+2R operands. For i positive, H_{i+1} on the prescribed first operand [m+R](U a_{i−1}) and any second one gives U a_{i−1} Hᵢ. The next surplus operand now completes this call and produces m+1+R arguments of Hᵢ. Each layer therefore changes the number of arguments by m+R−2. There are always enough for this step since R ≥ 2. The last layer H₁ consumes p and w for some w. Its output

    p {x}ᵐ (xᴶ w) {x}ᴿ

has m+2R−2+(J−1)(m+R−2) = S further operands. For p = [m+R]E_s it starts with E_s x. For p = [m+R−1]E_s it starts with E_s x x. The last and penultimate x give exactly the two downward shifts. This also works for m = 0 and R = 2.

If the positive shift is q, any available length n can be raised by qS and then lowered by (q−1)S to n+S. Similarly S+1 is reversible. The two consecutive shifts give period one, so all nonnegative depths are available.

For R = 1, J ≥ 2 use [C043](../research/claims/C043.md) directly. For R = J = 1 the given E₂ supplies the upward shift one, so every positive depth is available. The next construction will give identity as well.

## Exchange and composition

The following argument covers R ≥ 2 and also R = J = 1. [SingleDelay](../formal/FrontierResearch/SingleDelay.lean) gives exchange after p extra equal arguments. We only need p = 0 and p = R−1. Define

    L_p(a) = V(E_{m+R}, V(U a,E_{2R−1+p})).

Then L_p(a) x {y}ᵖ converts to x a. The inner E discards all but one of the 2R+p operands. This leaves (U a)ᴶ ([J(m+R)]x) with one more operand. Each layer uses one and appends m+R+1. Thus the delayed x receives J(m+R)+1 arguments with last a, as required. Write L = L₀.

For J = 1 take H(f,g) = V(g,V(f,E_{2R})). Then H(f,g) x gives E_{2R} (f (g x)) {f}ᴿ {g}ᴿ and hence f (g x). The identity H(L(K),K) works without E₀.

For J ≥ 2 put I = E₀ and F_p(a) = L_p([m+R]a). We have F_{R−1}(a) (U y) {z}ᴿ =β a y. Use this to build G_i(a) acting on x as a (Uⁱ x).

    G_{J−1}(a) = V(U,F_{R−1}(a))
    G_{i−1}(a) = V(I,G_i(F_{R−1}(a)))       for i > 1.

Each line supplies exactly the R operands needed after the input headed by U. Write Q(a) = G₁(F₀(a)), so Q(a) x y =β a x. Set A = Q applied J−2 times to g and T = F₀(A). Then T (T (U x)) =β A x. Each further application of T supplies one operand and removes a Q. This gives Tᴶ (U x) =β g x, including J = 2. Finally put

    H(f,g) = G₁(V(T,Qᴿ(f))).

Here Qᴿ denotes R iterations of the tree constructor Q. They consume the R copies of T, leaving f (g x). [SingleTrim](../formal/FrontierResearch/SingleTrim.lean) verifies the equations with the displayed operands, without cancelling applications.

## The closed conclusion

In either construction f occurs just once in H(f,g) and this expression exposes a lambda. Use [the earlier abstraction](2026-12-14-single-series.md#closing-the-construction) to get b y z =β f y (g (z K)). For R ≥ 2 set c = H(E_{R−1},b), and for R = 1 use c = b. Now V(K x,c) K gives c x {K x}ᴿ. After R−1 erasures this is b x (K x) =β f x (g x). Abstract x and compose with identity to expose a real lambda. [SingleWire](../formal/FrontierResearch/SingleWire.lean) closes this construction by congruence and applies the original closed criterion. The target includes non-normalizing closed terms.

## Checks and limits

Run `python3.12 -B notes/2026-12-14-single-project.py`. For R ≥ 2 the [checker](2026-12-14-single-project.py) raises a depth until the gap from the requested depth can be written as a sum of S and S+1. This terminates because any A S+B with 0 ≤ B ≤ A has such a decomposition and every sufficiently large number has this form. For J = R = 1 it needs only upward shifts. It then contracts the displayed witnesses for identity, exchange, composition and S with free names. The [first five controls](../results/single-project.txt) use K,U alone. The other five add exactly the postulated projection P of depth d. Only the sufficiency direction is exercised in those controls. The unbounded result and the closed β step are in Lean.

**Question at C044, resolved by C057 and C060.** For J ≤ R and R ≥ 2, which pairs in this family can realize the required projection? At m = 0 and J = R = 1 the answer is negative by [SinglePower.smallest](../formal/FrontierResearch/SinglePower.lean) and the new criterion, even though the conditional control succeeds with P supplied. In particular the argument does not decide J = R = 2. A failure proof has to handle a stored operand that becomes active on later input. Testing only on a list of inert operands inside a larger program can miss this activation.
