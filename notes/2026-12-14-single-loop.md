# A third basis with four leaves

Let U t b x = b (t x) b. The repeated b has a use that is easy to miss. It can supply the next argument to a program which has already used its first copy. A sequence of such arguments lets us erase an exact number of operands.

Here is a closed K,U tree D with D x =β K (K x). All equations below are β-conversions with arbitrary terms for the free letters. Write K⁰ x = x, Kⁱ⁺¹ x = K (Kⁱ x) and Tᵢ = Kⁱ K. In particular T₀ = K. Every argument following Kⁱ x for i > 0 removes one wrapper.

## Three elementary programs

Use the definitions on the left to check the actions on the right by firing U and K.

    A₁   = U K (U K)                A₁ x   = x (K x)
    B(d) = U (U (K d)) (U K)        B(d) x = x d x (U (K d) x)
    C(d) = U U (U (K (U (K d))))    C(d) x = x (U x) d (x (U x))

Both B(d) and C(d) take Tₛ₊₃ to Tₛ. Their different first arguments will matter on inputs other than towers. Put

    Aⱼ = C(T_{8j−5})     for 2 ≤ j ≤ 4
    Aⱼ = B(T₃₀)          for 5 ≤ j ≤ 8
    Q₀(z) = U z
    Qⱼ(z) = U Aⱼ Qⱼ₋₁(z)   for 1 ≤ j ≤ 8.

Then Q₁(z) y = y (K y) (z (U z)) (A₁ y). It removes three wrappers from a tower. Each further level first removes three by Aⱼ and finally supplies Qⱼ₋₁(z) as one extra operand, so

    Qⱼ(z) T_{s+4j−1} = Tₛ     for 1 ≤ j ≤ 8.

The key step is that for j ≥ 2, if Aⱼ a = T_{4j−5}, then

    Qⱼ(z) a w = Qⱼ₋₁(z) (Aⱼ a) Qⱼ₋₁(z) w = K Qⱼ₋₁(z) w = Qⱼ₋₁(z).

## Choosing the seven inputs

Let P₀ = K, and Pᵢ = U rᵢ Pᵢ₋₁ for 1 ≤ i ≤ 16. Take rᵢ = U A_{9−i} through i = 8, r₉ = U and rᵢ = K for 10 ≤ i ≤ 16. Thus P₁ y = r₁ y and Pᵢ y = Pᵢ₋₁ (rᵢ y) Pᵢ₋₁. In particular

    P₉ y = Q₈(y) P₁ P₂ … P₈.

We need Aⱼ Pₘ = T_{4j−5} at m = 17−2j.

| j | m | Tower index | Input used by Aⱼ |
|---|---|---|---|
| 8 | 1 | 27 | T₃₀ |
| 7 | 3 | 23 | T₃₀ |
| 6 | 5 | 19 | T₃₀ |
| 5 | 7 | 15 | T₃₀ |
| 4 | 9 | 11 | T₂₇ |
| 3 | 11 | 7 | T₁₉ |
| 2 | 13 | 3 | T₁₁ |

For the first four rows, say that p has index h when p u = Tₕ for every u. If p has index h+1, U t p has index h. For 1 ≤ i ≤ 8, if p has index d+2i−1, then Pᵢ p has index d. Indeed P₁ p acts as U A₈ p. At the next stage rᵢ p lowers the index once, the preceding stage lowers it by 2(i−1)−1, and the extra Pᵢ₋₁ argument lowers it once more. Taking p = T₃₀ of index 29 gives B(T₃₀) Pᵢ = T_{29−2i} after the **two** further arguments. This proves the four entries and hence P₉ y = Q₄(y).

For each later row we already have Pₘ y = Qⱼ(K^{m−9} y). Use y = U Pₘ. Now C(T_{8j−5}) Pₘ first gives that Qⱼ a tower of index 8j−5 and then one more argument, leaving index (8j−5)−(4j−1)−1 = 4j−5. This proves the row. Also

    Pₘ₊₂ y = Pₘ (K² y) Pₘ Pₘ₊₁ = Qⱼ₋₁(K^{m−7} y).

Thus P₁₅ y = Q₁(K⁶ y). Set D = P₁₆. With z = K⁷ x and a = A₁ P₁₅ we have

    D x = Q₁(z) P₁₅ = a (z (U z)) a = a (K⁶ x) a.
    a   = P₁₅ (K P₁₅) = Q₁(K⁶ (K P₁₅)).

The displayed Q₁ action puts three arguments on K⁶ x, and the final a supplies a fourth. The result is K² x. This proves [SingleLoop.projection](../formal/FrontierResearch/SingleLoop.lean).

## From D to completeness

Take H(f,g) = U g (U f D). Then H(f,g) x = D (f (g x)) D (U f D) = f (g x). Put d₃ = H(K,D), d₅ = H(D,d₃), so dᵢ y = Kⁱ y. Given an older parameter a, put

    b = B(a)
    s = H(U d₃ b, H(U,U))
    L(a) = U s (U (K d₅)).

Indeed U d₃ b y = b (K³ y) b = y b. Hence r = s x = U (U x) b. Expand L(a) x to r d₅ r. With w = U x d₅ this is b w b r. The action of B(a) gives w a w (U (K a) w) b r. Since w a = d₅ (x a) d₅, exactly five operands are discarded, leaving x a. The [open exchange and composition criterion](2026-12-14-single-uniform.md) now gives closed completeness. This step is important because identity on new names alone would be insufficient.

[SingleLoopBasis.four_leaves](../formal/FrontierResearch/SingleLoopBasis.lean) combines this result with the [exclusions](2026-12-14-single-four.md). Exactly three bodies with four leaves and every binder present work, namely t x (b x), b x (t x) and b (t x) b. The [60 with x doubled](../research/claims/C040.md) still have exactly two bases.

## Controls

The parity idea in the [route](2026-12-14-single-route.md) was false. The [independent reducer](2026-12-14-single-loop.py) gives a counterexample with six operands and tests all seven tower calculations, D and the two open actions. It also builds an explicit K,U tree and checks its four-input action by separate head paths. These are positive computational controls. The closed β proof above uses the open criterion, independently of the size of any particular search.

Run `python3.12 -B notes/2026-12-14-single-loop.py` for the [counts and prefix hashes](../results/single-loop.txt). Tree sizes count repeated subtrees each time. No minimality is claimed. The [arbitrary multiplicity question](../research/questions/Q004.md) is open.
