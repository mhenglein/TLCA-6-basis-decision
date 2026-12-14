# A trailing block can supply arbitrarily many erasures

Write C₀(z) = z and Cᵢ₊₁(z) = (z z) Cᵢ(z). Fix h ≥ 7. Each of the following rules forms a basis with K under [closed untyped β](../research/problem.md).

    U a b z = b (a z) Cₕ(z)        (trailing)
    U a b z = b (a Cₕ(z) z) z      (inner)

The first has 2h+2 occurrences of z and the second has 2h+3. Both have one operand following the a-headed subtree. This refutes the idea that every such operand obstructs completeness. The decisive feature of Cₕ is that for any t with t t =β K, its value Cₕ(t) converts to Kʰ t. One can carry the input in t even though the self-application discards it.

## A common construction

Write [i]x = Kⁱ x, A = [5]K. Use the following operations, separately in each case.

| Operation | Trailing | Inner |
|---|---|---|
| R[z] | Cₕ(z) | z |
| w(a) | U a | U (K a) |
| W(a,b) | w(a) b | w(a) b |
| G | U K (K K) | U K K |
| G z | K (Cₕ(z)) | Cₕ(z) |

In both cases W(a,b) z = b (a z) R[z]. Put T(c) = W(w(K A),w(K c)). By three applications of the rule,

    T(c) z = z A R[c] R[R[z]].

Hence t = T(c) gives t t = K, since two expansions put exactly five operands on A. We will store c = [d]x in t using x only once in the initial program.

Use a list of unary operators f₁,…,fₘ. Starting from Pₘ₊₁ = G, put Pᵢ = W(fᵢ,Pᵢ₊₁). Then P₁ x gives G on fₘ (… (f₁ x) …) with m further operands. Each step leaves one. Choose the list as follows.

* Trailing case. Take d = h−2 and d+1 copies of K followed by U and w(w(K A)). The result of the nested operations is t. G t = K (Cₕ(t)) = [h+1]t. Since m = d+3 = h+1, P₁ x = t.
* Inner case. Take d = h−4 and d+2 copies of K followed by U and w(w(K A)). The extra K pads the first argument of U in w. Again the result is t. Now G t = [h]t and m = d+4 = h, so P₁ x = t.

Set D = W(P₁,w(K (K K))). We have

    D x = t (K K) R[R[x]] = R[c] R[R[x]].

In the trailing case Cₕ(c) removes two K wrappers because h is positive and Cₕ(c) has c at the head with two operands. In the inner case R[c] = c. The remaining operand removes one wrapper in either case. Both give D x = [h−5]x.

## Reaching depth two

Call Eᵢ a program whose action is Eᵢ x = [i]x. Then W(Eᵢ,Eⱼ) gives depth i+j−1 for positive j. If L x returns x with k further operands, W(Eᵢ,L) lowers depth by k+1 provided i ≥ k+1.

**Trailing.** J = W(K,G) sends x to Cₕ(K x), hence to x with one additional operand. This lowers depth by two. For odd h, lower h−5 to two. For even h, lower to three. From depth three we can raise any depth by two, so reach 3h+7.

For the last decrease take F = U U (U U (U K U)). With B = U (U x), expansion of F x gives Cₕ(B) with three further operands. Each step Cⱼ₊₁(B) = B B Cⱼ(B) peels off one level, since

    B B y = y (x (U x R[y])) R[U x R[y]] R[R[y]].

Thus C₁(B) gives x with four operands by firing B once more. Induction gives Cₕ(B) with x at the head and 3h+1 operands. Consequently F appends 3h+4 operands. W(E_{3h+7},F) gives depth two. See [SingleCascade](../formal/FrontierResearch/SingleCascade.lean).

**Inner.** G and T(K) append two and three operands respectively, lowering depths by three and four. Also W(Eᵢ,Eᵢ) gives depth 2i−1. Lower by threes to 2, 3 or 4. Use 3 → 5 → 2 or 4 → 7 → 3 → 5 → 2 as needed. See [SingleInside](../formal/FrontierResearch/SingleInside.lean).

All depth programs keep an actual U prefix with two operands and hence expose a lambda before the last argument. The two `projection_closed` theorems use conversion under that binder. Now apply [SingleCriterion.criterion](../formal/FrontierResearch/SingleCriterion.lean) at one trailing block. No η rule or external projection is used.

## A limit of the single-square argument

Even at h = 1 the [transmission bound](2026-12-14-single-arity.md) for a selected subterm fails in the trailing family. Put B = K K, t = T([2]X). Then t t →* K and t B →* X. Since G t gives [h+1]t, the segment G t {F}ʰ⁺¹ B →* t B loses h+1 operands at a selected copy of t. This concerns a term t that already contains X. It does not decide completeness for the small h.

The [literal checker](2026-12-14-single-cascade.py) tests the counterexample through h = 22 and both depth-two programs starting at h = 7. At h = 7 the trailing witness uses 33 leaves and 116 whole head contractions on two fillers. The inner witness uses 41 and 173. See the [output](../results/single-cascade.txt). These sizes describe the constructed programs. Neither the sizes nor the sufficient threshold are claimed minimal.
