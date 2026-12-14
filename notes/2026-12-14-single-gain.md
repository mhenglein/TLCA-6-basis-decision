# A net arity threshold for arbitrary multiplicity

Use [closed untyped β](../research/problem.md). A **trace** is a finite path of whole head contractions

    p F X … X   →*   F s₁ … sₖ

with p a closed K,U application tree, n inert copies of X on the left and F a distinct inert name. The residual terms sᵢ are completely unrestricted. The net gain is n−k. Only positive gains will matter. Write E_d for a tree representing the closed term λx.[d]x, where [d]x nests K around x d times.

## Amplification theorem

Suppose there is a construction W(a,b) from closed trees exposing a lambda and satisfying under the binder

    W(a,b) x =β b (aᴶ x) u₁ … uᴿ.

Here J,R ≥ 1 and the uᵢ may depend on a,b,x. More precisely, the Lean interface [SinglePump.Kit](../formal/FrontierResearch/SinglePump.lean) uses actual weakenings of closed trees, the exposed lambda before application and the equation for every x in the one-variable context.

**Then projections of unbounded depth exist if and only if some trace has J(n−k) > R.** This is [SinglePump.equivalence](../formal/FrontierResearch/SinglePump.lean).

For necessity use a depth above R and [the exact trace theorem](2026-12-14-single-tail.md). For sufficiency regard a trace as an action n → k on stacks. With any argument y replacing F and any n operands, the result converts to y with k operands. The same name X may be replaced independently at its different initial occurrences. [SingleNet](../formal/FrontierResearch/SingleNet.lean) uses the matching relation of [SingleProbe](../formal/FrontierResearch/SingleProbe.lean). At a copied subterm the replacement is the one chosen for that subterm. This proves the action without reducing any residual operands.

Two observations now suffice.

1. An action n → k also gives n+t → k+t by appending t operands.
2. Write n = k+δ and g = Jδ−R > 0. If a acts k+δ → k and b acts s → k, then W(a,b) acts s+g → k. Indeed b receives R+s+g = s+Jδ operands. This leaves k+Jδ operands on aᴶ x. Successive uses of a remove δ each by observation 1.

For any requested lower bound D, extend the original action by (R−1)n at both ends. The counts become Rn and l = k+(R−1)n. Use this extended action in both roles of observation 2 initially, then keep a fixed and repeat the construction R(l+D) times in total. The resulting b acts Ri → l for i = n+(l+D)g. Iterating W(K,−) exactly i times now supplies b with [Ji]x and Ri extra operands. This gives [Ji−l]x, of depth at least D. As n is positive, the outermost call exposes a lambda. Opening it under the binder gives an actual closed representative. No passage from pointwise equality by η is needed.

## Instances

The padded operations for [earlier repeats](2026-12-14-single-project.md) and [last repeats](2026-12-14-single-tail.md) both satisfy the interface. [SingleGain](../formal/FrontierResearch/SingleGain.lean) gives the following consequences.

* For U a b z = b (a z) S[z], with S any nonempty tree on z, completeness is equivalent to an odd-depth leaf of S and some trace with gain at least two. This uses the [conditional leaf theorem](2026-12-14-single-parity.md).
* In the last-repeat form A P₁ … Pₘ (B Q₁ … Qₙ x) R₁ … Rᵣ, the P,Q,R are nonempty trees on x and A,B are t,b in either order. For r ≥ 1 the theorem applies with J = 1, R = r. At r = 2 completeness is equivalent to A = b or m > 0, **together with** a trace of gain at least three. Indeed W(K,E_d) lowers any positive depth by one, so obtain the required depth three. For larger r this decrease is by r−1 and the argument alone does not fill the possible residue gap. The [general proof](2026-12-14-single-threshold.md) now resolves it by parity.
* For U t b x = b {t}ᵐ (tᴶ x) {t}ᴿ, where braces denote separate slots, the condition J(n−k) > R on some trace is equivalent to completeness except for (m,J,R) = (0,1,1). That rule fails by parity. The exact joint statement including the exception is [SingleLeading.criterion](../formal/FrontierResearch/SingleLeading.lean). For R ≥ 2 any depth d with Jd > R suffices by [SingleProject.wider](../formal/FrontierResearch/SingleProject.lean). For R = 1 and J > 1 the pair is already complete.

### The boundary J = R = 1

For m = 1 use [the odd-prefix construction](2026-12-14-single-odd.md). For m ≥ 2 use W(a,b) = U a ([m]b). Any E_s with s ≥ 2 lets W(E_s,E_d) raise depth d by s−1. For C = [m−1]E_d or [m−2]E_d, expand

    W(U,U C) x = U x {C}ᵐ (C U) C
               = C {x}ᵐ (x C) x {C}ᵐ⁻² (C U) C.

Selecting the last leading x leaves m+2 operands on E_d x. Selecting the preceding x leaves m+3. These consecutive decreases and the positive increase give depth two from depth one. Indeed each decrease q is reversible on the set of available depths. Starting at d, raise q times by s−1, then lower s−2 times by q to reach d+q. Thus raise one by m+3 and lower by m+2. The actual proof uses [SingleShift.both](../formal/FrontierResearch/SingleShift.lean). This step uses only a nontrivial initial depth, with no upper bound on it.

## Checks and limits

Run `python3.12 -B notes/2026-12-14-single-gain.py`. The [direct reducer](2026-12-14-single-gain.py) checks both sides of the count calculation with distinct inert inputs and tests both leading choices for m = 2 through 12. In the [output](../results/single-gain.txt) the first three rows use only K and U. The other rows supply a projection as a control. These give no evidence that that projection is available without the extra primitive.

**Open.** Is the set of attainable net gains bounded by the threshold? The proof says that a single violation implies unbounded gain. It supplies no bound on the first witness or its running time. For example, is every trace for U t b x = b (t x) ((x x) x) of gain at most one? Its trailing tree has a leaf at odd depth. The answer therefore decides that rule.
