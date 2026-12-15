# A test for the third slot

15 December 2026 · [Issue 92](https://github.com/mhenglein/TLCA-6-basis-decision/issues/92) · [Initial plan](../2026-12-15-last-route.md) · Candidate reduction for independent checking

Use closed β without η. Keep K. Write [j]x for j nested K wrappers, τj=[j]K, S(x)=x x, W(a,b)=U a b. Applications associate left. The last rule is

    U a b z = b (a z) R[z] (z z).

The only other symbols in R are parentheses. Put k=z z, V(z)=z τ2, g=V(z) τ2 K (all K in these expressions are k). We use P(a,b) as a pair and make two records T(y), C(q) defined below. J(z) switches modes. For a program m, p(z) starts an evaluator with k,g as its two primitive symbols and m as its only input. The payload q of a computing record holds the evaluator configuration.

## Gate

In this paragraph [j] uses k for K. Let Y₀=z. To form Yᵢ₊₁ put

    v=[6]Yᵢ,    A=g v τ3 k,    B=g v k k,    Yᵢ₊₁=A (A B).

Write H for a sufficiently large even number, w=H+32. Define R as

    J(z) (p(z)^5 ([H]Y₅)) S(z) ... S(z)       (w final operands),

where p^5 means five nested applications as operator. At k=K,g=U each A reduces to K, B to v K (K K) and Yᵢ₊₁ to [6]Yᵢ. At J=K and p=K this gives R[z] =β [4]z. At J=K E, k=K it gives E with w copies of K. Since w is even, a terminal answer K or K K survives this suffix. The computation can accumulate such suffixes without ever trying to erase a variable number of arguments from a live input.

## Negative argument

Use passes and walks from SingleFollow, with an activation to bare X through the selected copy. In the absence of a successful closed test, prove by strong induction on pass length that

* every such pass by f on u gains at most one, and at one f reaches the bare K by whole head steps,
* at zero either f reaches U, f reaches U a b with both a,b reaching K, or f u reaches K (u u).

In particular a self pass on an active u gains at most −1. The first two neutral operators and bare K are dead. The last alternative would force the live u u to reach K (u u), impossible by the strictly smaller activation time.

Within a walk on a z-tree bound a left edge by −1 and a right edge by the bound for a shorter pass. The extra activation premise follows by walking the rest of the selected path. Thus S(z) has bound −1, any tree has its depth as bound, and any right edge gains at most zero unless its left sibling reaches K. Choose H at least the activation-independent bounds on J and p. The g expression has bound at most 4 and τ3 has bound at most 4.

If Yᵢ has bound D≥0 then Yᵢ₊₁ has bound D+6 when k,g reach K,U, and D+5 otherwise. Indeed, if k does not reach K, v has bound D. Otherwise v has bound D+6. Entering through the left subtree of either A application costs one and there is at most one other right edge. The bound on A is at most D+5 (entering v costs two final pushes and at most one gain). If A does not reach K then both passes from A to B contribute at most zero. If A reaches K and k reaches K, a pass through g on v cannot gain one. At gain zero it must use the bare U alternative. Otherwise g v reaches v or K (v v), and after two arguments A would still have a K with a stored operand, since v starts with six wrappers. The same holds for bare K as operator. This proves the stated bounds including every side exit.

Thus Y₅ has bound 25 unless k,g reach K,U, when its bound is 30. In the latter case p cannot reach K because after substitution it is β-convertible to the unsuccessful closed test. All five such passes gain at most zero. In either case the unpadded part of R has bound H+31. A walk in R thus has bound zero, with equality only via the very last square and a K prefix, so R[u] reaches K (u u) then.

Now inspect the pass constructors. Bare U selects a in b (a z) R[z] S(z), with two extra supplied operands, two final pushes, at most one for b and a push of z. Its bound is zero. U a selects b and gains at most 1−3. U a b via a z gains at most 1+1−2 with equality forcing both a,b to reach K. Via R the bound is 1+0−1 and equality leaves K (z z) after the prefix K and the last operand. Via S the bound is 1−1 with the same residue. This closes the induction. SingleFollowHead.obstruction requires gain two for a basis.

## Record operations and return

In the following display K,U stand for the actual primitive rules, or for k,g when writing a term inside R.

    L(A,c) = W(U (K A), U (K c))
    L(A,c) h → h A R[c] S(c) R[R[h]] S(R[h]) S(h)
    P(a,b) = L([4]a,[3]b)
    P(a,b) K → a,     P(a,b) τ2 → b
    D(d,q) = P(d,P(U,q))
    M(d,q,y) = W(L(τ19,[7]D(d,q)),U y)
    T(y) = M(K,K,y),      C(q) = M(τ1,q,K).

M h gives h the same six fields as L followed by y R[h], R[R[h]], S(R[h]), S(h). M M gives τ19 on 19 operands (the first A and two lists of nine), hence K. Also M τ2 gives D and T(y) τ6 gives y R[τ6] S(R[τ6]) S(τ6). Thus k=K and g=U on both records. J reads d,q, selecting K on the return record and K applied to the interpreter step on the computing record. For a tag s=K or K K use s (s X) Y s to select X or Y.

Let G=W(K,K K), so G x → R[x]. On successful input R[T(y)] gives [4]T(y). Put L₀=L(τ19,[7]D(K,K)) and

    P₀=W(U,W(U L₀,G)),      Pⱼ₊₁=W(K,W(Pⱼ,G)).

Then Pⱼ x =β T([j]x) since the two W calls supply four operands after the argument to G. Finally W(P₉,U (K τ6)) x yields [3]x, since the read at τ6 puts three arguments on y and the outer calls add three. This closed operator gives the trace on three inert operands required by SingleCriterion.trace for two trailing blocks. There is no η inference.

## Machine and input

Encode SK syntax with two stop markers, one for acceptance and one for rejection, by constant tags and pairs. Use a stack machine starting at m with the reject and accept markers as its first two operands. At an application push the right child. At K pop two inputs and continue on the first. At S pop three inputs f,h,x and continue on f with inputs x and h x. Reject on an insufficient stack. Each move returns G C(q') at the new configuration q', on w additional copies of K. Stops return K or K K. Show strict descent of β head cost, with accumulated suffixes, if the closed test converts to K. Conversely a finite accepting run gives K.

Interpret the same machine in ordinary λ-calculus, assigning distinct free names to the two stops, and interpret SK by its usual rules. A run to the accept marker with no extra operands means conversion to its name. Require the stack to be empty at acceptance. Prove the converse by standardization down to a name. Apply the existing SK source simulation and index diagonal. Bound the input-dependent H linearly on the fixed decoder series, using its unary form. Prove the full writer and promise, including counts. Independent literal testing and formal replay remain required.

## Readback correction

The first draft used 21 instead of 19 at self-application. The first operand of a ten-field call is consumed by the second expansion. The remaining path has one operand and two tails of nine. The Lean reduction to K exposed the discrepancy. The record and the return stage now use τ19.

## Checked version

The outline above is historical. The [proof](../../paper/slot-last.tex) and [replay](README.md) use the following precise bounds.

- The [neutral case](../../formal/FrontierResearch/Last1215Bounds.lean) only needs that the operator f cannot be active on any stack and that f u reaches u. The proof of that alternative for a partial U uses the two copies of K as described above. The classification also permits the bare U and K (u u) alternatives.
- The [layer calculation](../../formal/FrontierResearch/Last1215Layers.lean) uses the depth bound 6 for g. The earlier 4 is unnecessary. In fact the square has bound −1, wrapping by k three times gives a bound of 1 for τ2, and applying the fork bound twice gives at most 2 for V(V(z)). Its application to k has bound at most 1.
- In a [qualifying pass](../../formal/FrontierResearch/Last1215Exclusion.lean), the active trace selects an occurrence inside the operand itself. The minimum over all stacks is essential. The final bound concerns the entire closed term with its actual exit stack.
- A separate [marker substitution](../../formal/FrontierResearch/Last1215Net.lean) handles arbitrary residual operands and the exact threshold in C056. The successful construction supplies the three-wrapper projection independently.
