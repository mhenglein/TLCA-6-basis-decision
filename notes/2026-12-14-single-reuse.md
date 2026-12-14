# Reuse turns one stored copy into unbounded projections

Take K and U a b z → b (a z) R[z], for any application tree R with only z at the leaves. Under [closed β](../research/problem.md), the following is an **exact decision for every R=S[z] z**.

* With S=z, the pair fails by the [one-operand bound](2026-12-14-single-arity.md).
* With any nonleaf S, the pair is a basis. In particular U a b z → b (a z) ((z z) z) works.

See [SingleReuse.right](../formal/FrontierResearch/SingleReuse.lean). More generally we give a finite positive test for unrestricted R. A negative result of the test leaves the basis question unresolved.

## Reuse

Write W(a,b)=U a b, [n]x for n iterations of K around x, and R²[x]=R[R[x]]. Keep the terms of [the chain proof](2026-12-14-single-chain.md). For a chosen integer w≥0 put

    A=[w]K,    L=W(U (K A),U (K K)),     T(y)=W(L,U y),     G=W(K,K K).

By direct expansion

    T(y) z =β z A R[K] R²[z] (y R[z]) R²[z],
    G z =β K R[z].

Suppose that for a fixed H≥1 and **every y** we have

    R[T(y)] =β [H]T(y).

The Lean parameter h of Returns is H−1. In particular G T(y) gives [H+1]T(y). For any old operator p, let E(n,p) wrap W(K,·) around p exactly n times. Then E(n,p) x gives p ([n]x) on n further operands. The following operators are closed K,U trees.

    P_(H−1) = E(H−1,W(U,W(U L,G))),
    P_(j+H) = E(H,W(Pⱼ,G)).

**Claim.** Pⱼ x =β T([j]x) at every displayed index. In the initial case set y=[H−1]x. The two central calls give G T(y) on R[U y],R[y], followed by H−1 further operands. The H+1 erasures leave T(y). At the inductive step set v=[H]x. Before the H further operands, W(Pⱼ,G) v gives G (Pⱼ v) R[v]. Use the previous equation. Again H+1 erasures leave precisely T([j+H]x). This step is why even H=1 works.

Once j≥4 put D=W(Pⱼ,U ([4]K)). On x it gives

    T([j]x) ([3]K) R²[x] =β ([j]x) R[[3]K] R²[x] =β [j−2]x.

The [fourth slot](../formal/FrontierResearch/SingleChain.lean) is read by erasing three entries, selecting that slot, and dropping the fifth. There are now arbitrarily large projection depths. For a formal closed representative [SingleRear.closed](../formal/FrontierResearch/SingleRear.lean) uses W(D,K), exposes its last binder, and proves the equation below that binder. There is no appeal to η. By [SingleParity.with_wrapper](../formal/FrontierResearch/SingleParity.lean), **under the return hypothesis** completeness is equivalent to the presence of an odd-depth leaf of R.

## Every positive chain height works

Define wt(z)=4, wt(z B₁ … Bₖ)=4+k+wt(B₁) at k≥1. Suppose

    R = S₁ (S₂ (… (S_H z)…))

with H≥1, each Sᵢ nonleaf and wt(Sᵢ)=w. For t=T(y), every Sᵢ[t] reduces up to β to A with w operands, hence K, by [SingleFactor.reach](../formal/FrontierResearch/SingleFactor.lean). In detail, the first operand B₁[t] receives A and four more slots. The result B₁[t] A contributes wt(B₁)+1 operands at A, by induction or the five-slot equation at a leaf. The remaining k−1 give the stated total. Therefore R[t] gives [H]t. For H=1 the last leaf has odd depth. At H≥2 the paths following the first operand recursively in S₁ and S₂ give leaves at opposite parities, since their weights agree. This proves [SingleReuse.chain](../formal/FrontierResearch/SingleReuse.lean) and the result at every R=S[z] z by choosing w=wt(S) for nonleaf S. With no factors R=z fails the parity check.

## A finite test beyond the chain grammar

For each w from 0 to wt(R)−1, evaluate R bottom up using four forms of information. The marker t means T(y), K means K, a held value v means K applied to a term representing v, and ⋆ stands for any term. The unknowns are independent even when printed with the same symbol.

* K on an argument holds it. A held value on any argument returns its content. An unknown operator gives unknown.
* On a known argument v, t gives v A ⋆ ⋆ ⋆ ⋆. For t t use two expansions to get A A followed by eight unknowns. Applying t to an unknown gives unknown. These instructions define a finite table operation on values, including any depth of nested holds.

If the result is t held H≥1 times, the test succeeds. [SingleSymbol.sound](../formal/FrontierResearch/SingleSymbol.lean) interprets every intermediate value by conversion at arbitrary y. Thus success gives exactly the required return equation. For example with w=9 we get t t=K, then ((t t) t) t=t. Hence R=(z z) (((z z) z) z) succeeds with H=1, although its two factors have unequal weights. Every positive equal-weight chain succeeds as well.

**Why stop at wt(R)?** On a nonleaf S whenever w≥wt(S), the abstract answer is K held w−wt(S) times. At S=z z this is the double expansion, costing nine. At S=z B with B nonleaf the answer on B loses five more holds. An additional right operand removes one hold. The hypotheses supply all those holds, including equality at the boundary. At a leaf the height is zero. Thus searching all natural weights for this particular certificate gains nothing. [SingleSymbolBound.exact_range](../formal/FrontierResearch/SingleSymbolBound.lean) formalizes both directions.

**Why no extra parity test?** Consider a subtree whose leaves all have the same depth parity e. Write m for the parity of w. At parity e the following invariant holds.

1. K requires e=m. The marker requires even e. An unknown has no condition.
2. A hold contains a value satisfying the invariant at the opposite parity. Holding the marker requires even m. A hold can never immediately contain a held marker.

For K on a value both input parities equal m, so holding a marker requires even m. Holding a held marker would need odd e=m and even m simultaneously. A held operator discards one argument and flips parity. Thus dropping any four or eight slots preserves parity. At a marker both input parities are even, and A has even parity by its w holds. For t t apply the same rules to A A before the eight drops. These are the cases in [SingleSymbolParity](../formal/FrontierResearch/SingleSymbolParity.lean). Consequently if every leaf were even, a successful result could neither hold the marker once nor hold it twice or more. A success therefore supplies the odd leaf as well as the projection, proving completeness.

## Independent controls

After building the modules run `python3.12 notes/2026-12-14-single-reuse.py`. The [script](2026-12-14-single-reuse.py) compares the bottom-up Lean values to a separate head machine. It strips pending K's with one operand and expands the marker on the actual stack. It compares heights including zero and unknown, and separately compares the final Boolean. All [41,658 comparisons](../results/single-reuse.txt) agree on all trees through nine leaves and weights through wt(R)+1. Of the 1,430 trees with nine leaves, 481 pass. The rest receive no verdict from this test.

The script also constructs 27 closed trees and uses only literal grouped K,U head steps. It checks every accepted R through six leaves and three longer chains. Each witness is applied to X first with repeated inert fillers and no surplus, then with distinct fillers and one surplus sentinel. Both runs must give X with exactly the specified remainder. At R=(z z) z the 59-leaf tree printed in the results takes 3,162 steps and gives depth two. The limit of 1,800,000 contractions per observation was never reached.

### A second witness and a failed shortcut

For R[z]=(z z) z only, there is an independent 63-leaf witness. Change the constants to

    A=[9]K,   B=[6]K,   c=[2]B,   L=W(U (K A),U (K c)),
    T(y)=W(L,U y),     G=W(K,K K),     P=W(U,W(U L,G)).

Now R[c]=B and T(y) z gives z A B R²[z] (y R[z]) R²[z]. Expanding twice gives T(y) T(v)=K by the nine operands on A. Also T(y) (K T(v)) gives y R[K T(v)]. Indeed K discards A, then T(v) receives B followed by three more operands. The seventh of the resulting eight operands on B is y R[K T(v)]. The first six are skipped and the eighth discarded.

Put q(x)=T(K x), d(x)=K q(x). We have R[T(y)]=K T(y), P y=T(y), q(x) d(v)=x. With Q=W(K,W(P,G)), D′=W(Q,G), we have Q x=q(x), D′ x=d(x). For an old operator f put r(f)=W(f,G), e(f)=r(W(f,D′)). These act as R[f x] and d(f x) respectively. Thus W(g,e(f)) x=q(f (g x)). Applying r to that operator twice gives a tree H(f,g) with H(f,g) x =β f (g x), because R[q(u)]=d(u) and R[d(u)]=u. This argument uses explicit operators at every step. The [literal checks](../results/single-reuse.txt) take 6,317 steps for H(K,K) and 6,315 for the open computation, preserving a surplus marker. The Lean proof of completeness above is independent of this calculation.

Replacing an active operand by a fresh name in an arbitrary successful path can invalidate it. For z=[3]K, D′ X F z reaches bare X, and W(P,G) X F z reaches X R[z]. In either expression replacing z by F gives head F on five operands. Thus one cannot infer the desired inert trace just from an active suffix of this kind. Both replacements were tested directly.

**Open.** The other three-leaf tree R=z (z z) fails this symbolic test. Can any closed program remove at least two net operands for that rule? More generally the decision problem for [unrestricted blocks](../research/questions/Q004.md) remains open.
