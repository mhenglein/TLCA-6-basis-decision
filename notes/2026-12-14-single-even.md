# The entire one-and-one boundary

For m ≥ 0 set U t b x = b {t}ᵐ (t x) t. Braces denote separate slots. Under [closed β](../research/problem.md), **K and U form a basis exactly when m > 0**. At zero the occurrences preserve depth parity, excluding identity. [The odd counts](2026-12-14-single-odd.md) are already positive. This note gives the even cases. [SingleEqual.complete](../formal/FrontierResearch/SingleEqual.lean) combines all counts.

## Even m ≥ 4

Write [i]x for K nested i times around x and W(a,b) = U a ([m]b). Thus W(a,b) x = b (a x) a. Set

    N = 2m+3, d = 3m+2
    c = [5m+3]U,    L = W(K,U c)
    C = [N−1]K,     g = U C
    Y = [d](g x),   t = W(L,U Y),    F = U t.

Here F depends on x. All equalities below mean β conversion. The two expansions are

    L z = z {c}ᵐ⁻¹ (c K) c
    t z = z {c}ᵐ⁻¹ (c K) c {Y}ᵐ (Y L) Y.

Thus t supplies N operands starting with c and ending with Y. Substituting t for z twice gives c with 2N−1 = 4m+5 operands. Hence t t = [m−2]U. Also t C = K Y. These equations imply three useful actions.

1. **F K z = F.** After K selects the first of the m copies of t, at least one more copy remains. The t t at the head then has m−3 copies of t, followed by t z and t. Its m−2 wrappers leave U t.
2. **F (U L) z = F.** For any B, expanding F (U B) z gives t B with 2m+1 more operands ending in t. At B = L, expanding t L gives L c with N−1 more operands. Expanding L c gives c with m+1. Altogether c receives 5m+4 operands, the last t. This gives U t.
3. **F g z = [m+2](g x).** Use B = C and t C = K Y. The 2m+1 operands leave Y with 2m, as claimed.

These steps use no information about z. See [SingleRoll](../formal/FrontierResearch/SingleRoll.lean).

Start with the following ordered list of operators.

    g, d copies of K, U, m copies of K, U L, U.

For operators a₁,…,aⱼ form P = W(a₁,W(a₂,…W(aⱼ,K)…)). Its action on x composes the operators in the stated order, then supplies the reversed list with the first U removed by the final K. This gives

    P x = F (U L) {K}ᵐ U {K}ᵈ g.

The first pair gives F by action 2. The remaining m−1 copies of K followed by U are pairs starting with K. So are the d copies of K. By action 1 what remains is F g. Now supply m+4 arbitrary operands. The first invokes action 3, the next m+2 erase the wrappers and the final one, say z, gives g x z = x {C}ᵐ (C z) C. The net gain is exactly two.

One use of W(K,−) pads the input with K and provides one further operand. Applying this operation m+4 times to P thus gives [2]x. Opening the last call under a binder proves the actual closed representation. This is [SingleEven.complete](../formal/FrontierResearch/SingleEven.lean) using [SinglePump.project](../formal/FrontierResearch/SinglePump.lean) and the [projection theorem](2026-12-14-single-project.md).

## The count two

At m = 2 the first action above need not hold for arbitrary z. Retain the program and the six final W(K,−) operations, but take

    N = 11,    c = [3]K,    v = [16]U
    L = W(W(K,U c), U v),    C = [10]K.

Only three resets are needed. Substitution in F (U L) K, F K U and F K K returns F in 44, 53 and 49 whole head steps respectively. Here t supplies eleven operands with last operand Y. The exit via t C = K Y still works.

The Lean proof does not rely on these reported counts. [SingleEval](../formal/FrontierResearch/SingleEval.lean) proves a bounded evaluator sound for arbitrary ternary bodies. It records the pending stack explicitly. A descent into the operator of an application leaves the assembled term unchanged. Each contraction gives a genuine head step, and stopping at the fuel limit gives a reflexive path. [SingleEqual.small](../formal/FrontierResearch/SingleEqual.lean) uses kernel reduction to check both closedness and the final bare head F of the raw probe with two inert inputs. This probe F is an inert name, unrelated to the abbreviation U t in the calculation. The fuel counts descents as well as contractions. A failed evaluation proves no exclusion.

## Replay and scope

Run `python3.12 -B notes/2026-12-14-single-even.py`. The [independent reducer](2026-12-14-single-even.py) checks the net and bare heads on literal K,U trees at each even m from 2 to 26. The [recorded step counts](../results/single-even.txt) use distinct inert arguments. All unbounded quantifiers are handled by the proof. The question for larger trailing counts at J ≤ R was open at this stage. [C060](../research/claims/C060.md) now settles it positively.
