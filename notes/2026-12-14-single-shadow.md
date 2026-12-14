# What a repeated subtree can erase

Use closed untyped β as in [the problem](../research/problem.md). Consider K together with U a b z → M. The [whole-body test](../formal/FrontierResearch/SingleShadowTest.lean) below is sufficient to exclude a basis for any application tree M on the three names. It accepts missing and repeated slots. A failed test gives no verdict.

## A decision theorem

In the inner family write

    M = b (a Q₁[z] … Qₙ[z] z) z.
    F₀ = z,             F_(d+1) = F_d F_d.
    L(d,0) = z,         L(d,h+1) = F_d L(d,h).

A block may be an isolated F_d or any L(d,h). Choose d independently for each block. **The pair is a basis exactly when some line L(d,h) at position i has h ≥ n−i+2.** An isolated F_d occupies one position and never suffices by itself. The empty list fails. This includes the right combs and square chains of [C077](../research/claims/C077.md) at d=0 and d=1 respectively. See [sharp and empty](../formal/FrontierResearch/SingleShadowDecision.lean).

For instance a single F₂=(z z)(z z) fails even though its maximum of right minus left steps is two and the parity obstruction fails. But a single L(2,2)=F₂ (F₂ z) works. The fixed factor within a line matters. Taking the successive factors z z and z gives F₂ back. A path with a large surplus of right steps need not suffice, even if that surplus is arbitrarily large.

## Following one occurrence

Use [the grouped head machine](../formal/FrontierResearch/SingleTrace.lean) on binary trees of K, U and the two free names X,F. The stack lists the next operand first. A pass through p on t begins at p t with stack E and stops at the selected occurrence of t with stack R, before reducing that occurrence. Its gain is |E|−|R|. Other copies of t can run. The count records whole head contractions, including steps within p.

In [SingleFollow](../formal/FrontierResearch/SingleFollow.lean) a walk selects a slot in a displayed body. Going left pushes one operand, for gain −1. Going right passes through the left child on the right child, then continues inside the latter. At K a pass gains one. At a partly supplied K the first new argument is erased, so no pass exists. At U, U a or U a b the selected input occupies slot a, b or z respectively. Completing the call adds 2, 1 or 0 to the walk gain.

The predicate Active tracks a final exposed X originating in the displayed term and records the residual stack size. Splitting at an application gives either a left origin or a pass followed by an origin in the right child. Splitting through the body of a U call reconstructs a walk and its selected slot. This lets us reverse every grouped head step, starting from the exposed X. A term without X cannot be the source. Hence a closed β representative of λx.K (K x), applied to X,F,F, gives a pass of gain two, since only the first operand contains X. See [SingleFollowHead.obstruction](../formal/FrontierResearch/SingleFollowHead.lean) and [SingleVisible.need](../formal/FrontierResearch/SingleVisible.lean). No η rule or completeness for open targets is needed.

## A simultaneous bound

Say p is K-headed if it reduces by grouped head steps alone to K s for some s. It then cannot pass its next operand. The forced head steps can be stripped from any proposed pass, leaving the partly supplied K case.

Prove simultaneously by induction on pass count that every gain is at most one and that at equality p t is K-headed, reaching K t itself when t is K-headed. This is the first level of the following condition on a term u relative to t.

* At level one, u is K-headed and reaches K t when t is K-headed.
* At level j+1 for j positive, u is K-headed and u v has level j for every v.

The condition is preserved by prepending head reductions. The [level rules](../formal/FrontierResearch/SingleShadowBase.lean) explain how to propagate it. A left edge consumes one level. If a right edge is maximal and the right child has positive level j, its K head forces the parent to reach K applied to that child. This gives level j+1. For level one, a maximal right edge suffices when its right child is the literal selected input, or when a K-headed input is impossible.

On a walk, mark each left sibling passed through at a right step. A later node equal to a mark cannot be K-headed because it instantiated to the very same term. A right step from such a node has gain at most zero. Otherwise use one as the upper bound. All the constituent passes are shorter because the U step has already been charged.

## The finite test

A loose query with integer budget d asks for gain at most d. Its optional flag rules out a K-headed input at equality. A tight query with positive budget j asks for gain at most j with level j at equality. Lean stores j−1. The following rules give [the checker](../formal/FrontierResearch/SingleShadowAsk.lean) and [its interpretation](../formal/FrontierResearch/SingleShadowSound.lean).

* At an unrelated leaf succeed. At a selected leaf the gain is zero. Every tight test passes. A loose test passes for d positive or d zero without the flag.
* On the left raise the budget by one, retaining the kind of query. Two more options are available if the current node is marked. For unflagged d≥0 a tight left budget of d+2 suffices. Equality would make the parent K-headed. For flagged d=0 a tight left budget of one suffices. At equality a K-headed t would make the left child reach K t and the parent reach t, again impossible.
* On the right insert the left sibling into the marks. For a loose query subtract the edge bound, dropping the flag if the literal selected variable is now marked. In that case the selected input has passed an operand, already ruling out its K head.
* On a tight query at a marked node ask for a loose, unflagged right budget j−1. The edge contributes at most zero, so equality at j is impossible. At an unmarked node with j≥2 ask for a tight right budget j−1. For j=1 accept a literal selected right child or ask for loose zero, flagged unless the selected variable is now marked.

Both child tests are required. The recursion descends strictly into subtrees. Ask for unflagged loose −2 and −1 at a and b, and tight one at z. The saturation costs above make the gains in the first two cases at most zero. The third gives exactly the required induction statement after prepending the U step. K and steps within p preserve the statement directly. Gain two is therefore impossible.

## Perfect trees and lists

The [perfect-tree induction](../formal/FrontierResearch/SingleShadowSquare.lean) proves every positive tight test at F_d for the z slot. For loose tests any positive allowance suffices. Zero suffices on a marked nonleaf F_d even with the flag. Indeed the right edge from the marked node costs zero, and at the next square the identical sibling is marked. At the final pair z z the left z removes the flag. A left step always adds one to the available budget.

More generally consider

    A P₁ … Pₘ (B Q₁ … Qₙ z) R₁ … Rᵣ z

in either order of a,b, with n+r≥1 if A=b. Here r counts the blocks **before** the final bare z. The older slots meet the first two tests by their offsets. For the z test the available positive budgets at Pᵢ, Qᵢ and Rᵢ are m−i+r+2, n−i+r+1 and r−i+1 respectively. At each block it suffices to pass both the tight and unflagged loose tests at its budget for all initial marks. So all three lists may simultaneously contain arbitrary perfect trees. See [SingleShadowLists.check and negative](../formal/FrontierResearch/SingleShadowLists.lean).

In the inner family replace the old path maximum by ρ. Charge zero at a leaf, one at any perfect nonleaf, and max(ρ(left)−1,ρ(right)+1) otherwise. This never exceeds the old maximum. A positive budget at least ρ suffices for both tests. At a nonperfect fork apply induction, observing that with just one unit available the right child must have ρ zero and thus be z. Therefore some ρ(Qᵢ)≥n−i+2 is necessary. For n=0 the whole-body test alone misses the case. [SingleShadowRho.necessary](../formal/FrontierResearch/SingleShadowRho.lean) invokes the previous offset theorem there.

For L(d,h), induction gives ρ≤h. For a sufficient height use the right-comb rank at d=0 and the [equal-weight construction](../formal/FrontierResearch/SingleInnerChain.lean) for d positive. All factors within that line are then identical nonleaves. This proves the stated equivalence. For arbitrary lists [verdict](../formal/FrontierResearch/SingleShadowDecision.lean) combines the C077 positive test, ρ and the whole-body exclusion. None leaves the question open.

## Checks and limits

Run `python3.12 -B notes/2026-12-14-single-shadow.py` after building SingleShadowDecision. The [independent checker](2026-12-14-single-shadow.py) uses sets of all feasible budgets computed bottom up, direct paths with perfect trees recognized by uniform leaf depth, and the earlier literal head interpreter. The finite range covers every budget queried from the root because each descent changes it by at most two. [Results](../results/single-shadow.txt) agreed with Lean across 6,918 inner lists through nine block leaves, including the empty list. The earlier 2,982 exclusions increase to 3,225. The positive count remains 1,901 and 1,792 verdicts are unknown. All 14,424 coded lists of lengths one to three matched the formula. These count codes, which may coincide as trees. Three explicit depth-two witnesses reached the required head, including one with 12,490,421 grouped steps.

On the original 60 bodies this one obstruction alone gives just two exclusions and rejects neither positive. The full [classification](../formal/FrontierResearch/SingleDecision.lean) uses additional invariants. General decidability remains **open**. Can one also charge zero at a literal self-application, using the time until a selected occurrence can first supply the final head? This would address nonleaf trailing blocks for which the last right step currently has full cost.
