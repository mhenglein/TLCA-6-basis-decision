# Route for the single-repeat test

14 December 2026. [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69), from `c897f55cdd352e01cba3d6a87a3b4e46d5529fc5`. Work on the original [closed β problem](../research/problem.md). Inputs are K and U t b x with a finite applicative body. Two binders occur exactly once and the third can occur any number of times. All program trees and all closed pure targets are allowed.

1. Extract consequences of closed completeness by representing the closed terms for identity, exchange and composition, then applying them to fresh names. For a necessary test we can even use a single older name twice in the composition target. Prove a bridge from conversion to complete head steps on raw K,U trees, using weak head exposure, step determinism and the exact number of operands. Descend into an operand only after reaching its free head. Avoid any principle that cancels an application on a fresh variable.
2. Certify a sufficient test for failure. Look for inductive predicates on raw trees that hold at P x, are preserved under all grouped head steps including excess operands, and contradict one of the target observations. Start with C037 and C040 and test more general path and argument invariants. Check that distinct conditions cover both older argument orders and allow arbitrary padding trees. Use the closed construction in LastBlock for positive cases.
3. Check the entire two-copy promise by generating syntax from counts or proving an exhaustive decomposition in Lean. Compare with the earlier independent enumerator. Extend to x-only subtrees, starting with A (B x) (x x), and treat repetition in either earlier position separately. Seek explicit positive constructions to falsify overstrong negative conditions. A search cutoff gives no negative information.
4. Read back the formal hypotheses, seek independent review and run infrastructure, regression, declaration and kernel checks on the combined tree. Record which cases have a total test and which remain open, with the next question and replay details.

## Extending the boundary

After the five-module proof of C040, test the stronger conjecture that the inner spine must **end** at a bare x. For necessity use two classes of stored operands. One class allows x. The other forbids reaching bare x. Show that a nonleaf tree on an operand of the first class is in the second and that grouped steps preserve a suffix of one or two such operands, accounting for K. For sufficiency when the inner spine is last, try an explicit retraction. Use K padding to obtain composition and to project the last outer tree R. Pass K nested d times on x through the rule, where d is the number of arguments at the head of R. Use R again inside the inner branch. Check conversion under the final binder. This would leave a trailing outer suffix, as well as the earlier-repeat cases, to investigate separately.

## A different target for a trailing argument

For U t b x = t (b Q₁…Qₙ) R₁…Rᵣ, r positive, try to rule out exchange rather than composition. Let Eⱼ be K nested j times on a free name f. Close K, U and all terms convertible to Eⱼ under application. Call this class P. Generate L from x, P terms unequal to every Eⱼ, terms with an excess argument after reaching f, and applications of two L terms. Try to preserve L under every whole head contraction. The critical case has fixed older parameters and a live final input. A child that is forced to Eⱼ can be absorbed by the first older parameter independently of the final input. If all trailing arguments are ignored, the original partial U was itself an eraser. Check both missing binders under β. Testing this in the swapped order and with a leading list is separate work.

## Earlier repetitions

For the family T (T^j x) B with either order of T and B, try the observation x (f x). If an iterate T V can reach head f, then T W does too whenever W has head f. Replay the successful path after replacing V by W. If the new head comes from W the desired observation is already forced. Use this property to prevent an f-headed operand containing x on any successful path to head x. For B (T x) T try the depth test and the eraser test separately. In the two remaining smallest shapes the final name is confined to the last operand.

Try to widen the exact eraser argument to an eventual free head f after some number of extra x arguments. Such a head survives arbitrary replacements of selected x leaves. Its stability under replacing any subtree by another term with that eventual head would allow whole groups of second-parameter children to be treated together, even when the second parameter repeats.

For T^(j+1) x (B T … T) with at least one T after B, aim for a direct exchange invariant in both orders. A closed prefix P applied to a name f is safe to store if no further string of fresh x operands gives it head f. If P = U a b, the older terms are closed. The same absence must hold for T f since an eventual head f propagates through all iterates and all additional operands. If f arrives earlier at the B slot, saturation protects it as an applied head. Check closure under steps for stored and fully supplied rules. A bare f cannot be stored. To exclude a spurious witness x f, require P to be closed over *both* names, and extract P directly from the actual closed representative.

## Three copies

The input enumeration leaves a single unknown at three copies. Derive the same implication without enumeration. If an outer suffix survives and the Q list ends in x, there are at least two one-letter blocks. With exactly three leaves, three blocks must all be leaves and the path test applies. With two blocks the trailing argument is x x. Use the first-head exclusion in one order and keep the other as a literal open proposition.

## Earlier repetitions can be positive

Test U t b x = b (tʲ(x)) t for j ≥ 2. The exchange expression L(a) = U K (U (U a) K) suggests an identity via counting appended arguments, at least when j is even. To recover ordinary composition, first produce a term acting as A after j−1 unary U applications by U U (L(K A)). Try to descend to one application using I. Then use K to undo extra repetitions. Check the generic action of every macro on arbitrary terms.

To avoid any unproved implication from open to closed equations, work one level under the last binder. Older inputs are literally weakenings of trees. Build contexts linear in one argument from older terms, abstract them using identity, exchange and composition. In U (K x) b K, the two useful operands of b are x and K x. Aim for b y z = f y (g (z K)) by abstracting y in composition of f y with the composition of g and exchange on K. Abstract x, then use a final composition with I whose head is a partially supplied U. Verify a real lambda before using RankOpen.enough.

A stronger construction inserts m earlier t slots before the iterated child. Pad b by m copies of K to recover the two-slot action. To account for uses of U *inside* terms, track the number of arguments appended to a variable. Under a numerical coprimality condition, positive and negative shifts should give all lengths by Euclid's algorithm. Use them to supply the correct number of nested K terms for exchange. Check the m = 0 and j = 2 boundaries, and seek counterexamples to necessity of the arithmetic condition.

## Beyond coprimality

After the coprime proof at 8396d59, aim for all m and J ≥ 2. Once identity is present, lengths can be increased by one, so only identity needs a fresh argument. For m positive use H_i = U^i x. With a suitable first argument H_{i+1} peels to H_i while supplying a new stack of arguments. Choose the final selector among the repeated x slots to compensate for the surplus. For m = 0 and odd J, independently try peeling two U applications at a time with an operation that appends three operands. The end must consume both the trailing operands and any surpluses. Test all constructions on actual trees.

## More than one trailing argument

For U t b x = b {t}ᵐ (tᴶ x) {t}ᴿ with J,R positive, aim to characterize completeness by one closed projection. Suppose a tree wraps its input in d copies of K, with Jd > R. Calling it in the t slot increases available wrapper depths by Jd−R. K itself works when J > R. For R ≥ 2 try to decrease depths by consecutive lengths S and S+1, with S = J(m+R−2)+R. Peel J copies of U as in SingleUnwind and use the last or penultimate t as the selected x. Positive and negative shifts should give all depths.

Use a wrapper before exchange to discard all but one unused operand. For composition take the earlier argument in two versions, ordinary exchange and exchange after R−1 erasures. After obtaining composition, prepend a delay of R−1 to the receiver in the copy test, giving precisely two useful operands. For J = 1 try two padded calls with a projection discarding 2R arguments instead. Check all counts and the separate case R = J = 1.

## A projection obstruction for the last-binder residual

For V t b x = b (t x) (x x), a head path P f x x to f is necessary. Give each occurrence of f weight left turns minus right turns. Starting with P closed gives weight 1, whereas the target has weight 0. K preserves this bound and V respects every input path except the path to the right z in z z. Try to compensate using more information at each application. Track two disjoint classes stable under head equivalence, one of which can carry the final name and one of which transmits a first operand with minimal loss. Require any weighted path to respect these classes. Search only for local proof inequalities and check the actual class closure and inversion steps independently. A failed constraint system would concern this proof template only.

The local grading attempt stalled. When T and N are the classes above and O is the remainder, an edge charging the right operand of O O with result N would have to pay its own cost plus the cost of a right turn in T N. The latter must be negative to let K erase an argument. Independently, V f fails to expose f with inert fillers but (V f) (V f) can expose f on one filler. The latter applies f to three operands. The projection question stays open.

## Replacing completeness by a single projection for all surviving last repetitions

A direct search with the projection D x y z = x supplied and binary composition H(f,g) x = f (g x) gave the exchange template V V (H(V (D a), V (K D))) x for V t b x = b (t x) (x x). Check it explicitly and extend the construction to every surviving shape from C041 and C042.

Write U t b x = A P… (B Q… x) R… with r ≥ 1 trailing blocks. Suppose E_{r+1} is available, where E_d x = [d]x. Pad A and B to produce W(a,b) x = b (a x) R… in either order. Then W(E_{r+1}, E_j) produces E_{j+1}, and H(f,g) = W(g,W(f,E_{2r})) acts by composition.

When A = b, lift the two partial calls of the exchange template through H and the padding. For h the head arity of the first R, feed [h+1]a to ensure that R₁[[h]a] returns a. Supply E_{4r−2} for the final erasures. When A = t and m > 0, instead supply an outer term that takes the final P, say y, to H(E_r,y). This is possible because y is rightmost in that expression up to K wrappers. Make the inner child equal to a. Then recover x from the last P by padding x as in SingleRetract. When A = t and m = 0 use the existing exclusion.

In both orders obtain identity by composition of exchange on K with K. Use W to project the first trailing block as an operation. Abstract one variable to feed two copies of that block to the two branches of S, erasing the r−1 other arguments first. Compose with the right inverse and close under an actual lambda. Check that the whole criterion applies under the precise closed β convention. A projection test may remain unresolved even when this equivalence is proved.

Strengthen the test for arbitrary ternary inputs. Try to prove that a closed β witness for λf.[d]f exists precisely when some closed K,U tree P has a grouped path P f {x}ᵈ to bare f. For the reverse implication keep a relation between a raw computation and its interpretation where each filler can be a different term. Before an additional input is consumed, the operator must reach a partial primitive. That supplies a genuine lambda at which one can bind a fresh variable. Repeat under weakening rather than cancelling applications. Include the outer f binder and d = 0.

## All three binder choices at the smallest multiplicity

C040 settles 60 inputs with x repeated twice. For the other 120, first generalize the syntactic guards to homogeneous subtrees on any letter and to arguments built from the outer head. A use of that head as the fresh X is terminal, so a guarded-argument condition need only hold when the supplied head is protected. Check every typed and untyped tree. Seek an exact structural characterization of any residuals and a bound-free reason for each result. Use independent raw reductions to falsify proposals. A finite search cannot exclude cases.

## Backward types on successful traces

Try a finite algebra of colors for application types. If the head has color A → b, type each demanded copy of the operand with a color from A. The domain A is a set of requested colors and may be empty. Start at the required bare free head. Reverse a trace step by collecting all the color demands on each slot. K therefore needs the color {a} → ∅ → a for every a. Each U needs all analogous colors obtained by annotating its body. Seek a distinguished class of colors containing all these primitive colors and closed under application when every demand is in the class. A projection trace ending at color a forces a closed tree with color {a} → ∅ → … → a. A finite algebra excluding that color would rule out the trace. Check the universal typing conditions by computing the possible sets of demands from the literal body. If the search fails it gives no verdict. If successful, prove the implication from raw paths without importing a semantics of the whole lambda calculus.

## Extraction with arbitrary later operands

For U t b z = a z (a d) in either order of a,d, an independent reader proposed a visibility classification. Call an X-free operator p visible if p X reaches bare X with some additional X-free stack. If a term is assembled by application from X-free parts and copies of q, and reaches X in n grouped head steps, aim to show q reaches X with an X-free stack in at most n steps. At a head copy of q, color its X leaves separately from all X in the other stack entries. Replay with each color erased in turn, using a different inert name. One version still succeeds. Either extract the head or disregard this copy and take a step. Crucially, duplicating an argument copies its colors.

Classify visible p by induction on the trace. For the operator a bound first the possible actions should be identity, K or exchange. For the opposite order use the rule itself instead of exchange. Check actions on arbitrary terms by β and the zero-operand case separately. The two-argument prefix reduces to a X (a d), so a must itself be visible. In the opposite order, when a acts like U, a further operand w gives w ((a d) X) (w d) and the stored expression cannot itself reach X with any stack. If successful, apply the closed projection bridge with two inert operands. Try the extraction argument also on the other residuals.

## Iterated diagonals

For the diagonal with a supplied first, replace a d by aⁿ d for n = j+1 positive. The original list of three actions is too narrow as a proof strategy. Try the more flexible disjunction K or cancellation, p x (p y) = x y. In the two-argument prefix use that the second operand begins with a. In the one-argument prefix extract a X from aⁿ X. When a cancels, p x y = y (aʲ x), so p x (p y) = (aʲ x) (aʲ y) and j cancellations finish. Test the required projection with p F as its first filler.

For a supplied second, keep the old three possibilities I, K and U, updating U's action. If a acts as U, put A = aⁿ d. With one further operand y the expression a X A y acts as A y (Aⁿ X). The head A has the form a L, so again the only X lies in copies of A X, which can never supply bare X. Handle the lack of a further operand by applying to a fresh inert term. Check both orders with the same rank measure and replay the uniterated case as j = 0.

## The last four-leaf case

Write U a b z = b (a z) b, and C_b(v) = b v b. The ordinary path weight decreases only at the trailing copy of b. An early attempt conjectured that no later free head can have that copy as its source. A self-use has to be justified for an arbitrary partially applied term b, including U a c. A bounded attempt to find a counterexample is inconclusive.

An alternative approach studies the effect of a closed p on one new variable Y. Fresh probes suggest that if p Y can ever expose head Y with additional Y-free stack entries, either p Y exposes Y with an odd positive number of operands without using those entries, or p has the action of K, U, or U a on Y. This would exclude identity. For p = U a b we have C_b(a Y). On a fresh z, C_b(z) appears either to discard z or to expose z with an even number of operands, including zero. When it exposes z with extra arguments, a = K and a = U c are easy. For a = U a stack can carry copies of U Y and activate another such copy before Y is exposed. Seek a simultaneous statement about the stack that accompanies the exposed head. The finite experiments suggest the conjecture only. Check for a failure also with longer active stacks.

## Two open tests for every repeated argument

C046 leaves an open four-leaf question. Seek a uniform reduction including all three repeated-argument positions, arbitrary multiplicity and self-applications. For a ternary rule with a repeated variable test for open applicative contexts L(f), H(f,g) over K,U and their displayed parameters, with L(f) x =β x f and H(f,g) x =β f (g x) on distinct free names. Begin with parameters occurring once each, a necessary condition by taking closed representatives of exchange and composition and applying them to the parameters. If possible remove even this requirement by marking the surviving occurrences. The goal is to justify these tests as sufficient under closed β. A search for the open contexts still has no a priori size bound.

Check the scope against Broda and Damas (1997) p. 604 n. 1, which refers to Statman (1986), Theorem 1, on extending affine bases to the pure calculus. Do not assume priority or depend on the exact unverified text. Here we need an explicit construction in the actual Lean definitions, including the passage from open applicative equalities to a closed representative before the next argument is given.

Build linear abstraction tools from the two tests. Composition must expose a lambda at the last argument. Use a head observation with distinct parameters, where a preexisting free head could not have the required argument. Exchange and composition give I via L(K) after K. Abstract one parameter at a time to obtain operators B,T that can be used in old terms.

For any body with a repeated slot, choose n at least every subtree's left-spine length. Form a Church pair P(v,w) k = k v w. A marker W₀ z = z and Wᵢ₊₁ z w = Wᵢ (P(z,w)) stores each operand it receives. Put Wₙ z into the repeated slot and Wₙ K in other slots. At each node with left-spine length h the interpretation is Wₙ₋ₕ applied to a payload. At a leaf the payload is z or K. At a fork it pairs the left payload with the whole right interpretation. A decoder peels any unused marker positions by supplying K and taking the left projection of the resulting pair.

Select two marked leaves. Until the paths diverge keep only the indicated side. At their first fork use a receiver that sends the selected left value to f and the selected right value to g, then applies the results. This receiver and each selection require only linear abstraction. The input z to U occurs in a single supplied marker, so the whole construction is linear before U is used. Turn it into S under a real lambda and use RankOpen.enough. Test all three positions, a literal square and nested self-application, and different remaining depths of the two branches.

For removing the one-occurrence restriction, replace the free occurrences in an arbitrary open applicative tree by fresh names, one per leaf, and remember a renaming onto the original parameters. A renaming cannot create a new head redex. Use Head.trace through that renaming to recover one specific source for the outer head and then for each operand of the target. Distinct observed parameters must have distinct source leaves. Set all others to K. Read the surviving implementation as two one-hole contexts joined at a single fork. Because the composition result at a new x has the form f (g x), its program must expose a lambda before taking x. This supplies the missing binder in the closed completeness proof.

## A single linear test

A separate reader found a way to combine the tests. Seek one applicative program P[a,b] over older names at arbitrary multiplicity, such that on fresh y,x it gives a x (b y). Check the actual head and both operands by separate paths. Set I = P[K,K] K, L(f) = P[I,K f] K and H(f,g) = P[P[K f,g],K] K. These expressions should pass both tests without constructing a closed P first. A closed representative of λa b y x.a x (b y) supplies the converse by application. Include explicit counterexamples to composition alone and to replacing this probe by a three-leaf linear test in the one-older, two-newer format.

## A positive candidate for b (t x) b

An independent search refuted the parity conjecture. Put C = U K, D = K³ K, E = U C (U D), B = U (U C) E, A = U U B and Z = K (X (U X)). Then A X reaches X (U X) Z (C Z) E (C E) B with six operands in 20 grouped steps. The same reader subsequently found a depth-two projection. Its 259 leaves and 5,832 whole steps for D F X X were independently replayed. Prove it by equations in Lean, checking the ordinary argument at each boundary.

Let Tᵢ = Kⁱ K. Put B(d) = U (U (K d)) (U K) and C(d) = U U (U (K (U (K d)))). Use A₁ = U K (U K), Aⱼ = C(T_{8j−5}) for j from 2 to 4, and Aⱼ = B(T₃₀) for j from 5 to 8. All but A₁ remove three wrappers. Starting with P₀ = K let Pᵢ = U rᵢ Pᵢ₋₁, rᵢ = U A_{9−i} through i = 8, then r₉ = U and r₁₀ … r₁₆ = K. Opening P₁₆ X gives Q₈(K⁷ X) P₁ … P₁₅ with Q₀(Z) = U Z and Qⱼ(Z) = U Aⱼ Qⱼ₋₁(Z).

Expect Qⱼ(Z) T_{4j−1+s} = Tₛ for 1 ≤ j ≤ 8. At m = 17−2j with j from 8 down to 2, aim for Aⱼ Pₘ = T_{4j−5}. Thus Qⱼ(Z) Pₘ W gives Qⱼ₋₁(Z). For j ≥ 5 directly expand Pₘ T₃₀. For j ≤ 4 use the previously obtained equations on Pₘ Y to compute C's second operand. P₁₅ Y should give Q₁(K⁶ Y), so A₁ P₁₅ reduces to K cubed around K P₁₅. Verify the final four erasures giving K² X. Use the composition H(f,g) = U g (U f P₁₆) and, with E₃ = H(K,P₁₆), E₅ = H(P₁₆,E₃), b = B(a), s = H(U E₃ b,H(U,U)), take L(a) = U s (U (K E₅)). These open witnesses should give the full result via the universal criterion.

Correction before formalizing the last step. A₁ P₁₅ converts to P₁₅ (K P₁₅), hence to Q₁(K⁶(K P₁₅)), not the initial guess of a constant. It receives two arguments. By Q₁(W) r s = r (K r) (W (U W)) (A₁ r) s it gives r four operands. Here r = K⁶ X and the result is K² X. At each of the four upper triggers use Pₘ T₃₀ with two more operands, so no η cancellation is needed.

## Consequences for the decision boundary

Check the two directions even on bodies with omitted parameters. At most three leaves suffice when no parameter repeats. The guard and last-only tests should reject these even if only open composition and exchange are given. This would remove all promises on the universal four-leaf probe. Apply the existing halting reduction and literal input theorem to the fixed linear target. Keep this unrestricted negative separate from Q004. For C044 and the permitted C045 residuals, try the still smaller test of open composition alone. Composition with K should build arbitrarily deep projections. Its exposure property must supply a genuine lambda at each positive depth.

## Odd leading counts at J = R = 1

An independent reader found the following positive candidate for every odd m. Write [i]x = Kⁱ x, W(a,b) = U a ([m]b), F_z = U z, H = [m+1]U and A = [m+1]K. Then W(a,b) z = b (a z) a, F_z H w = F_z and F_z A w = K z. Put Q = W(U,U H), L(g) = W(g,Q), M(g) = W(L(g),U H). Pair off H and its successor in the m copies followed by H U, H, w. Odd m gives Q z w = F_z. Similarly L(g) z = F_{g z} and M(g) z w = F_{g z}. A layer of L removes three operands beginning with A and a layer of M removes four with A in second place. For m ≥ 3 write m+1 as 3i+4j for i = 0 or 2. Form T by applying those layers to U. Test D = W(T,U A) on z v w, with (A T) in the last ignored position. For m = 1 test W(K,W(K,W(K,Q))). Confirm directly with independent raw checks and prove completeness via SingleCriterion.earlier. No inference for even m.

## The remaining three-copy rule

A separate analysis of V a b z = b (a z) (z z) suggests a stack bound. On any successful head path p X E →* X with p and E X-free, conjecture |E| ≤ 1. More generally track a specified occurrence t in p t, following only the copy that eventually supplies the free head. Stop at the exposure of that intact copy as operator, say with stack R. The desired bound is |E| ≤ |R|+1. A self-use t t selecting the right copy will require a strict version.

To test the argument, use one-hole application contexts and a marked step relating contexts. Allow each of the three choices at V's last argument. Fill the discarded marks with their actual unmarked values. A segment ends at a hole with some unmarked stack, with no primitive step allowed to inspect the hole itself. Prove composition and cutting at any containing block. The suffix must continue to a bare X from a selected occurrence inside t. Earlier activations of unselected copies are allowed. This restriction to bare X suffices for the projection obstruction.

Say M is live if it can expose bare X on an X-free stack. Use the bounded predicate Can already checked in SingleExtract, so no minimum or termination oracle is needed. Write M ≥ N for Can M n implying Can N n at each bound n, and M > N for implication at a strictly lower bound. For an application M N, a successful trace yields a trace from M or from N at the same bound by erasure and extraction. A head step decreases the bound strictly. Define L for live terms with weak head K u, V u or V h r with L(h). Define G(M,t) on a marked segment with |E| = |R|+1 by weak-head steps leading to K t, V t or V h r with G(h,t) on the subsequent exposure of h. In the latter two cases store the precise shorter transmission of h y through r, or t y through the intervening operand.

Prove three statements simultaneously by induction on the total length of the successful path. First prove the bound. At equality either p is dead and G(p t,t), or L(t) fails and p t > t t. In either case p t ≥ t. Second, if L(p), L(t) and |R| ≤ |E|, prove p t > t t. Third, consecutive G(M,Q), G(Q,t) segments starting with M y E imply G(M y,t) starting with stack E.

At V a b t the selected path in a t factors through b then a. The two losses |R|+1−|E| add exactly. If both are zero, a G case for a forces a G case for b, so use the third statement. In the other branch, transmission through b (a t) selects t t. Selection of the left t adds one to the loss. Selection of the right adds its own loss minus one. That loss is at least one because t is live and strict self-comparison is impossible. If L(t) it is at least two. For the third statement the V h r case composes under h first, then uses the resulting L(h y) in the equality case for r. Verify every invocation on a shorter trace, especially when one segment has length zero. Seek a counterexample if any of the comparisons fail.

### A simpler way to encode the selected occurrence

Instead of an explicit one-hole datatype, define Pass p t E R n directly by the seven ways in which the occurrence in t can become the operator. Include a step of p, K and both partial V cases. The full V case has the left path through b then a, the left copy in the square, and the right copy in the square, the last using a smaller Pass t t. Define Active M E n by a leaf X with empty stack, a left child passing its sibling onto the stack, or a right child reached through Pass. This expresses that the head of the eventual bare X comes from M. Prove both directions for a primitive head step with counts differing by one. Thus any ordinary successful path gives Active at its root.

Use existence of this marked Active on any stack for the delay comparisons. This removes the need to lift erasures through stored copies. Live is existence of a successful marked path, so it can never be witnessed solely by an external argument. The inequality for applications is immediate by inversion. Index G by the actual starting and exposure stacks and length. Its V h r clause stores the transmission through r and the G witness on h with its real stack. Induct on segment length alone if all recursive invocations decrease it. The supplied suffix just certifies Active at the exposed copy.

## Beyond V

The stronger stack endpoint works by letting the selected X stop with arbitrary operands. The first draft of SingleArity proves |E| ≤ |R|+1 for p X E →* X R with p and E X-free. Its self-transmission estimate suggests replacing the final square by an iterated square S₀(z)=z, Sᵢ₊₁(z)=Sᵢ(z) Sᵢ(z). Following a left child adds an operand. Following a right child at equal subtrees costs no operand because its live sibling cannot transmit its own copy at a loss. For L(t), the innermost move in the final square gains at least one operand even on the right. Delay of Sᵢ(t) is at least that of t t once i ≥ 1.

A second conjecture for r ≥ 2 concerns A P₁ … Pₘ (B Q₁ … Qₙ z) R₁ … Rᵣ in either order. Put e(z)=0, e(L L)=e(L) and e(L N)=min(e(L)+1,e(N)−1) at distinct children. Require m+1+r−i+e(Pᵢ), n+r−i+e(Qᵢ) and r−i+e(Rᵢ) for i<r all strictly positive, and Rᵣ a nontrivial iterated square. The final inner z has surplus r−1. At equality the only possibility in a saturated call is via Rᵣ, so the two weaker alternatives of dead operator or strictly larger delay than t t should suffice. Check the partial V cases in both orders before generalizing.

### Positive controls against a general trailing obstruction

Another reader found a contrary family. Let C₀(z)=z, C_{h+1}(z)=(z z) C_h(z). Conjecture U a b z = b (a z) C_h(z) positive for every h ≥ 9. Write R for C_h, W(a,b)=U a b, w(a)=U a, A=K⁵ K and T(c)=W(w(K A),w(K c)). Then T(c) z = z A R[c] R[R[z]], so t t = K for t=T(c). Thus R[t] = Kʰ t. With d=h−2 use d+1 copies of K, U, w(w(K A)) as unary operators f₁ through fₘ. Set Pₘ₊₁=U K (K K) and Pᵢ=W(fᵢ,Pᵢ₊₁). The m=h+1 extra operands give P₁ x = T(Kᵈ x). With J = W(K,W(K,K K)) take D=W(P₁,w(K(K J))). Expect projection depth h−7. Each W(E,J) lowers a depth by two. For even h reach depth three and use W(E,E₃) to raise by two to 3h+7. F = U U (U U (U K U)) should reach the head of its input with 3h+4 operands, by peeling a C_h with three new operands at each step. Then W(E,F) has depth two. Check h=9,10 explicitly and formalize for general h. This would refute a general exclusion with one nonleaf trailing block.

The corresponding inner-block form is U a b z = b (a C_h(z) z) z. Use w(a)=U(K a), W(a,b)=w(a)b, so the reduced two-slot operation acts with R[z]=z. Now take d=h−4 and d+2 copies of K followed by U and w(w(K A)), ending at U K K. The m=h stages again give P₁ x=T(Kᵈ x). D=W(P₁,w(K(K K))) should have depth h−5. For h ≥ 7 the depth k is at least two, so W(E,Eₖ) raises by k−1, while using U K K or T(K) instead should lower by three or four. Aim to reach depth two. Verify the distinction between the primitive U and its padded two-slot version in every formula.

Two improvements after the first projection proof. In the trailing case replace J in the receiver by K. This saves two operands, since T(c) (K K) y gives R[c] y directly. The initial depth should be h−5 for h ≥ 5. Lower and raise as before, now aiming at all h ≥ 7. In either position the separate reducer reached depth two at h = 7. A local warning already at h = 1 is t = T(K² X), B = K K, p = U K B. The raw calculations t t → K, t B → X and p t {F}^{h+1} B → t B show that a selected block t can lose h+1 operands even though t is live. This refutes an extension of the intermediate assertion, leaving the status of the small rules open.

## Conditional parity criterion for b (a z) R[z]

A reader supplied an ordinary proof that for this family an arbitrary closed wrapper Eδ x = Kᵟ x at any depth δ ≥ 2 suffices together with an odd-depth leaf of R. Necessity follows from the existing parity exclusion and a depth-two representative. This would replace the exact-depth constraint by a lower bound.

Let W(a,b)=U a b, ℓ the left-spine length of R. Combining two wrappers gives depth p+q−1. J = W(U,U(K K)) sends x to x with one operand, lowering depth by two. Even depth reaches depth two. Odd depth reaches depth three and hence all positive odd depths. If ℓ is odd, W(K,W(K,K K)) x gives R[K x], appending ℓ−1 operands, and so lowers depth ℓ+2 to two. For even ℓ use E₃ to form G(f,g,h)=W(h,W(g,W(f,E₃))) implementing f(g(h x)), with parameter depths 4,3,2 respectively. Put B=W(K,W(K,E₃)). For T_A(c)=W(U(K A),U(K c)) the action is x A R[c] R[R[x]]. Thus L(a)=W(U,T_B(K^ℓ a)) implements x a since U x B a = K²(x a). The parameter occurs once at even depth in L. Implement any one-hole expression with odd hole depth using L and G. Other parameter depths change parity. Check both orientations of every edge on the path.

A simplification of the proposed arbitrary-arity Church tuple uses a binary pair P z a r = r z a K. Input depths 3,2,1 have the required parities. Markers W₀=K and Wⱼ₊₁ z a = Wⱼ (K (P z a)) require just two-input abstraction. Fork data are K (P d_left val_right). Their left projection uses K, E₃, K and their right projection K, K K. A marker decoder has odd hole depth. At zero apply K. At successor apply K to get Wⱼ(K (P z K)), decode and use the left projection. A right branch descends to the whole value and hence requires another odd decoder, so each edge costs odd depth. An odd-depth leaf of R is reached from R[W_N y] by a decoder of even hole depth. Apply it to U K (K K) (W_N y) K, whose single y has depth three. The resulting one-hole expression has odd depth, hence gives identity. Then G(K,K,I) implements E₂. Close the resulting wrapper under an exposed lambda.

## A shorter sufficient threshold and variable left factors

An independent reader improves the trailing C_h threshold to h ≥ 5 by taking A=K⁹ K, L=T_A(K), t=W(L,U y). Then t z gives z A R[K] R[R[z]] (y R[z]) R[R[z]], t t = K and t (K³ K) = y R[K³ K]. The former chain with h−1 copies of K followed by U and U L ends at G=U K (K K), and gives t with y = K^{h−1}x. The receiver U (K⁴ K) then gives depth h−3.

Generalize C_h to a chain of h nonleaf left factors Sᵢ on z ending in z. For each nonleaf S=z S₁ … Sᵣ let w(S)=r+4+w(S₁), with w(z)=4. The argument along first operands should give S[t]=K at A=K^{w(S)} K. If all left factors have equal w, every layer supplies one K. Their selected paths have equal parity, so consecutive factors supply opposite leaf parities in the whole chain. Test this generalization with distinct factors, non-square factors and both height parities. This still requires the conditional parity theorem for odd wrapper depths.

### Explicit fixed-arity implementation

One can avoid a general abstraction theorem with graded variables. At ℓ even, E_{ℓ+1} is available. Use

    A = G(U,U U,G(U (U (K B)),U,E_{ℓ+1}))
    H = W(L(K),E₃)
    C = G(U A,U (L(H)), L(E₃))
    P = G(C,U,A).

Expect A z = U (L z). Then P z = C (U (A z)) = G(A z,L H,A), using L E₃ to exchange with E₃. Thus P z a = A z (U (L a) H) = G(L K,L a,L z). The required action on r follows. For Wⱼ₊₁ take G(L(U K (W(Wⱼ,E₃))),U,P). On z this gives G(Wⱼ,K,P z), as required. Every projection decoder applies a fixed list of operands. To append two at a time to an existing unary implementation D use G(L(b),L(a),D). This avoids any hole-parity binder rule in the formal proof.

## From exact arity to net arity

A further observation replaces the required bare head by a gain of two arguments for the trailing family. Suppose p F {X}ⁿ → F S with p closed and k = |S|. Starting at p iterate the operation W(K,−) n times. On x one now gets p ([n]x) with n operands, some active. Substitute these separately for the n inert inputs via SingleProbe.Matches. The output [n]x with k operands gives depth n−k when n ≥ k. Thus, after the odd-leaf check, a net gain n−k ≥ 2 suffices. The same construction exposes any exact depth from a prescribed difference. Check the argument in Lean. For r trailing blocks, a normalized call on each iteration supplies r operands. Look for the analogous gain threshold.

Let δ=n−k for a general inert-input exposure of a closed p in a residual form, with r ≥ 1. If δ>r, iterating normalized calls of this program on itself increases n each time by δ−r with k unchanged. Extending an exposure by t inert inputs increases both n and k by t. Round n up to a multiple of r and use W(K,−) as above to obtain arbitrarily large wrapper depths. Conversely completeness supplies gain r+1. Thus the possible gap between unbounded depth and a complete basis matters.

Among available depths p,q a normalized call yields p+q−r when nonnegative, and depth one is always present. For r>1, arbitrarily large depths should give every nonnegative integer congruent to one modulo the gcd of r−1 and all depth deviations d−1. For g>1 the necessary invariant on the body could be that each signed path offset, one per left edge and minus one per right edge, agrees with its binder offset 1,0,−1 modulo g. This is a genuine exclusion by the SinglePath argument. Test whether the converse follows in the presence of arbitrarily large wrappers by a version of the binary marker and composition argument. Do not assume that any extra operand supplied by a normalized call can be chosen freely.

The same net criterion applies to C044 if J multiplies the gain. Abstract both families by a closed operation call(a,b) whose action on z is b (a^J z) with R further operands. For positive J,R, a successful head trace p F {X}ⁿ → F S with k=|S| and J(n−k)>R should be equivalent to unbounded depths. Read the trace as a statement that p z with any n operands gives z with k arbitrary operands. Extend it by R fillers at both ends if needed. Write n=k+δ. Replacing a previous program q by call(p,q) increases its required count by Jδ−R with fixed output count k. Choose the initial count and number of iterations to make the total a multiple Rl. The operation call(K,−) iterated l times supplies exactly Rl operands to a program on K^{Jl} z. Taking l large gives any lower bound on the resulting depth Jl−k. Use SingleProject.wider when R ≥ 2, and the ability to decrease by one when R = 2 in C045. At J = R = 1 and m ≥ 2 in C044, try selecting the last and penultimate leading copies to remove m+2 or m+3 wrappers. Check m = 0,1 separately.

## Even leading copies at J = R = 1

An independent reader proposes the following construction for every even m ≥ 4. In the notation of the odd case let

    N = 2m+3, d = 3m+2, c = [5m+3]U, L = W(K,U c)
    C = [N−1]K, g = U C, Y = [d](g x), t = W(L,U Y), F = U t.

Expansion should give t z = z {c}^{m−1} (c K) c {Y}ᵐ (Y L) Y, with N slots. Thus t t = [m−2]U and F K z = F, the latter using m ≥ 3. Also F (U L) z gives t with first operand L and 2m+1 more ending at t. The t and L actions should yield c with 5m+4 operands ending in t, hence F. Finally F g z should give [m+2](g x), since t C = K Y. Each use of F needs two operands. Form a W chain with operators g, d copies of K, U, m copies of K, U L, U, in that order, ending with K. The reverse list supplies F with U L, m copies of K, U, d copies of K, g. Check the initial two operands and pair the K layers through the exceptional U. Expect the program on x and m+4 further operands to give x with m+2 operands, hence net gain two. Use the filling construction with exactly m+4 copies of W(K,−) to obtain depth two. Do not infer anything for m = 2 without checking F K z there.

For m = 2 an independent reader found a different L. Put c = [3]K, v = [16]U, L₀ = W(K,U c), L = W(L₀,U v), N = 11 and keep d = 8, C = [10]K. Now F K z needs separate checks at K and at U. Direct evaluation found F (U L) K, F K K, F K U returning F in 44, 49 and 53 contractions, respectively. Check this finite case by a kernel-reduced head evaluator with a proved soundness theorem to a whole-rule path. An alternative replaces c by [m+1]K and v by [6m+4]U throughout, giving N = 3m+5. This worked in small direct checks but increases the size of the witness. Retain the shorter original construction for m ≥ 4.

## Larger trailing counts in the earlier-repeat family

A reader proposes a second construction for J = 1, R ≥ 1 and m ≥ max(3,R+1). This is a candidate, separate from the even proof. Write M=m+R and B=m+2R. Define word(a₁,…,aₖ) by starting with K and successively replacing p by W(p,U aᵢ). Its action appends a list to the input. For the first coefficient a this list starts with m−1 copies of a, then a K, R copies of a, R−1 copies of K. A later coefficient b appends m copies of b, b p, R copies of b and R−1 copies of p, where p is the previous word. Set

    s=3B−1, N=5B−1, j=m+1−R, i=N+2B+j−3, k=N−2+s+R
    A=word([N+s+B−2]U,[k+M−i−1]U,[k−i−2]U)
    c=[i−1]K
    L=word(c,K,[2N−i+m−5]A,[2N+m−i−4]U)
    g=U ([N−R]K), d=3m+6R, Y=[d](g x), t=W(L,U Y), F=U t.

Check t t=[m−3]A and F (U L) z=F by following c in the lists and F K z=F at z=K,U,g by expanding A. F U z should also give F, and F g z should deliver [d−2M−R+3](g x). With the same chain as in the even proof the reverse list now contains R−1 copies of U, R copies of U L, mR copies of K, R copies of U, dR copies of K and R copies of g. The pairs should consume one g just when R is even. Expect n=m+2R+6+[R even], residual m+R+1. Seek a shorter argument or wider scope.

## Towards a net gain criterion for the full last-repeat form

An independent reader has proposed a proof for both orders, conditional on one wrapper above the trailing count r. Aim for the following equivalence. For the last-repeat form with r ≥ 1 in C045, completeness is equivalent to the order test, failure of SinglePath.aligned and a gain above r in C054. This would subsume the leaf criterion and allow any number and shape of leading, inner and trailing blocks. It would still leave open how to decide the gain.

Write D for the set of available depths. Instead of taking the gcd of an infinite set, use Period(D,q), meaning d+q belongs exactly when d does. A sufficiently large wrapper lets one increase by a fixed positive amount. Thus any fixed decrease valid above its size is a period by SingleShift.both. Periods include zero and are closed under sums, natural multiples and nonnegative differences. The operation W(a,b) x = b (a x) R₁[x] … Rᵣ[x] gives period r−1. If V x exposes x with k operands, then W(E_d,V) makes r+k a period. Aim to prove period two, hence all odd depths. If any derived period is odd then all depths are available, sufficient by a final exposed W(K,E_{2r}). Otherwise r is odd.

Here m,n are lengths of the P and Q lists. A chain of j unary operators f₁,…,fⱼ ending at V means W(f₁,W(f₂,…W(fⱼ,V)…)). It supplies V with the result of applying the operators in order, followed by jr operands. Thus it can send into V any expression t_y with a single y at its rightmost leaf, with fixed surplus if the right depth is fixed. Suppose V z exposes a nonleaf S[z] with a fixed surplus, and t_y v gives v with L operands, first a selectable constant A and at position j a payload with head y and a fixed operand count, 2 ≤ j < L. Follow the first head argument of S until reaching t_y t_y. Each head with p arguments adds L+p−1 operands if it descends. Expanding twice exposes A with 2L−1 operands before the common surplus. Both j and L+j−1 contain payloads. Select each separately by [position−1]K, always erasing a successor. The two resulting programs on y have counts differing by L−1. This forces period L−1.

For outer b, W(E_d,U K) gives period m+2r, hence m+2. If m=0 done. Otherwise U K K exposes P₁ with m+r−1 further operands. If P₁ is a leaf obtain period one. Else F_A is the chain of m copies of K ending at U ([n+1]A). It appends s=r(m+1) operands beginning with A. Take t_y=W(F_A,U y). Expect L=s+m+2r, j=s+m+1. The new period implies period m and thus two.

For outer t, m ≥ 1. W(K,W(E_d,U)) gives period m+3r−2 and W(E_d,U ([m]K)) gives n+2r−1, hence m+1 and n+1. U ([i−1]K) K gives period ℓ(Pᵢ)+m+2r−i, where ℓ is head arity. If m=1 or n=0 or P₂ is a leaf obtain period two directly. Otherwise set d=ℓ(Pₘ), c(a)=[ℓ(Q₁)]a and let F_a be a chain of d copies of K ending at U ([m−1](U ([m]K))) ([n+1]c(a)). This appends first a then k=n+2r−1+rd other operands. Put G_y=U K ([n]y), t_y=U ([m]F_{c(A)}) ([n](U ([m]G_y))). Use P₂ as the nonleaf. Expect j=n+m+ℓ(P₁), L=j+3r+k. Together with m+1,n+1,ℓ(P₁),d+2,r−1 the period L−1 should give two.

At odd r and no odd period, compose three operations using W(h,W(g,W(f,E_{3r}))). For outer b, m is even. Compose m copies of K then U ([n]a) to get S(a) x=W(a,x). W(U,S(K ([m]K))) should force even n. Also U K ([m+1]K) selects R₁, using a further operand if necessary, forcing ℓ(R₁) even. Obtain F x=U ([n]x) by composition and T_A(c)=W(S(K A),S(K c)). Then L(a)=W(F,T_{[m]E_{5r−2}}([ℓ(R₁)]a)) should give x a. For outer t, m,n odd, d even, ℓ(Q₁) odd by U ([m]K) K. Put q=k+r(n+2) and take L(a) to be a chain of n copies of K and U ([m]E_q) ending at F_a. In both orders the parameter in L is at even depth. Track these placements to implement a pair and the binary marker from C052. Put the marker on all three inputs to U, with a payload only on its final input. Then any z occurrence at even depth in the full body should yield identity by the even-length decoder with its first operand pending. Use W(I,E_{2r+1}) for an exposed depth r+1. Verify all placement parities, both decoder edges and the boundary r=1.

## Two uniform tests for the repeated first argument

The next target is U a b z = b {a}ᵐ (aᴶ z) {a}ʳ for m ≥ 0 and J,r ≥ 1. Try to remove the projection premise from C044. The case r = 1 is covered by C044 and C055. For r ≥ 2 look for a closed unary program with a net gain greater than r. This stronger condition suffices by SinglePump.deepen and SingleProject.wider. Use direct reduction on distinct inert arguments as a check on the proposed uniform proofs. The constructions below arose by extending the even case, with an independent simplification of the m = 0 case.

For m = 0 start from W(a,b) = U a b. A term A appends S if A z gives z followed by S. Put H(p,a) = W(U p,U a). Expect H to append (J+2)r operands, beginning with p applied to one operand and then Jr copies of p and r copies of a. Set L=W(H(c,a),H(p,b)), V=U L and T=Vᴶ(U²ᴶ Y), where Y=[Jd](gᴶ x), d=7r−4. Then T appends a list S whose first and second parts contain the selectors and the padded coefficients. The state G=U T T should send z to z with J+1 copies of S and r copies of T. Select at two adjacent indices according to the parity of the number of c resets to restore G from each control. Use B₁(X)=[r−1]X and Bₛ₊₁(X)=[r](U(K Bₛ(X))) to peel excess U layers from Uᴶ T and from U²ᴶ⁻¹ Y. Choose g to select the latter payload and exit to Y, taking care over the final r copies of T. The W chain of g, d copies of K, U, U, V should deliver T and then only controls that reset G, followed by r copies of g. Check a gain of (3J−2)r+1, including when J=1 and no nonfinal peel occurs. Formalize the list concatenations, the surplus after peeling and the exact application of C044.

For J = 1 and m ≥ 1 use the word construction above with an altered terminal receiver so that no F K g case is needed. For m ≥ 3 take i=N+2B−1. The second coefficient of A has depth k+M−i−2+[r=m−1]. For m = 2 replace the word by W(P,W(H,U v)) where P appends a short list beginning c,c K,c and H places two coefficients adjacently. For m = 1 let L=W(H,U v), c=[i−1](U A). The m = 1 odd-r case needs receiver W(U,U U) to adjust the count and pair the K and U calls. Check the exact exit of each selector before claiming the corresponding projection.

For m ≥ 1 and J ≥ 2 the same construction cannot be assumed to work. In particular (U L)ᴶ y z supplies J(m+r)−r operands to y before reaching Lᴶ z. A chain of K stages supplies padding only in multiples of J. Seek an alternative means to pass that prefix or use the extra leading copies as controls.

### Adjusting the remainder before an appender

Let M=m+r, m ≥ 1, r ≥ 2, J ≥ 2 and V=U L. A chain of M copies of K followed by U C transforms y to P_C(y)=(U C)ᴶ ([JM]y). On any operand z this gives y C, since the first JM operands are erased and the final operand is C. Thus it can replace one control by an arbitrary closed C. Define B₁⁰=[M−1]K, B₁¹=[M]K and Bᵢ₊₁ᵉ=[M](U Bᵢᵉ). A phase of U followed by P_{Bⱼᵉ} transforms y to a term which, given three controls, should reach y with J(M−2)−M−e+3 operands. Each nonfinal step adds M−2 operands and the last consumes two or three. This gives two shifts differing by one. For J ≥ 3 and J ≤ r the net shifts are positive. J=2 and odd r ≥ 3 give M ≥ 4, so shift zero works without a loss and shift one may lose one at M=4. Try J phases with d of the second kind, d ≡ −r modulo J. Against the JM−r extra operands of Vᴶ these should leave J²(M−2)−r−d operands. Use exactly that many K layers (in multiples of J) inside the phases before Uᴶ Y. Then T z should append S_Lᴶ and a single payload block even at nonzero remainder. Check all the extra U B and K reset obligations as well as the count itself.

## An earlier-repeat extension beyond simple types

Call a direct operand of a head t any child in the full left spine t P₁ … Pₖ. For two single-use binders b,x and arbitrary t, try to decide the input under the sole hypothesis that no t-headed subterm takes t itself as a direct operand. Simple typing implies this condition. Unlike the C038 argument do not require that a second operand of t cannot itself be a unary t-headed expression.

Assuming completeness, the unique x is bare and cannot lie wholly in the final child. Every t-only subtree must be t. If the root head is b we get C057 or its excluded opposite order. If it is t there are precisely two children. This leaves (tᵏ x) (tˡ (b {t}ⁿ)), k≥1. For n≥1 extend SingleIterate.checked by safely nesting t around the applied b. At n=l=0 use SinglePower. At n=0,k=1 and l>0 use SingleDiagonal.

For k≥2,l>0, n=0, study p with no X such that p X followed by some X-free operands reaches bare X. Induct on the path length to show that each such p acts on any y as [d]y for some d≥1. SingleExtract.extract ensures that a successful use of any number of copies of a X in a surrounding program forces such visibility for a on a no-longer path. In U a b X the source is inside aᵏ X. Substituting the induction conclusion gives depth kd−1≥1. In U a X z the source in aˡ X also forces visibility of a, yet aᵏ z erases this entire operand. Reverse the roles of the first two inputs for the opposite order. Thus no operator can act as identity. Generalize the right argument to any tree on t and t b. Check the quantifiers, including unrestricted X-free program arguments, in Lean.

For the powers construction C057, formalize generic list evaluation on terms under one binder. Prove the two constructions separately. Establish the appender and reset equations for symbolic programs and close the action by SinglePump.deepen and SingleProject.wider. Finally combine their unconditional conclusion with the earlier-repeat structural exclusions. Neither decision would decide general Q004.

### Leading-copy formalization in C057

Assume m ≥ 1 and 1 ≤ J ≤ r with r ≥ 2. Use zero-based list offsets. Specify an appender L with its length h, selector offset u−1 and just the required slots. Keep the length independent of all coefficients, including for the second appender A. A generic slot lemma should put a selected term at the head with a known operand count and the final T still present. Use it to handle T T, the V control and the remaining K and U controls without unfolding the layout. Check separately the short case m=J=1 and the second slot when m=1,J=r. Split the K and U pairing problem from the shift proof. The K controls start a pair only before K or U. For m=1 the phases have even length. For m≥2, U can start a pair before any operand.

For nonzero remainder let q=⌈r/J⌉, s=Jq−r. Then l=J(M−2)−q ≥ 1. At a phase boundary with c kind-1 phases remaining, ≥3 and ≥2+c operands suffice. A kind-0 phase loses none and a kind-1 phase loses at most one, since J≥2 and M≥4. This avoids a special propagation argument for J=2, M=4. Track the shift by an equality with natural sums on both sides. Use the explicit β-conversion under one binder and gain theorem as at zero leading count. Discharge Powers only after the full m≥1 construction, then read back the exact syntax and typing promises.

### Earlier words with direct self arguments

Fix U a b z → b {a}ᵐ ρ_a(z) {a}ʳ. A word ρ starts with L, acting by v ↦ a v. Further letters are L or D, acting by v ↦ v a in the latter case. Read from z outwards. The previous positive theorem handles all-L words of positive length except m=0,J=r=1. Test an exclusion for m≥2 and r≥1 when the word ends in D, every prefix has nonnegative balance (#L minus #D), and the total d is at most r. Include d=0. The simplest new obstruction with strictly positive total is LLD.

Use X-free terms p and stacks. Define head visibility by existence of a run from p X with such a stack to head X, allowing any residual operands. Mark the copies of a X in ρ_a(X) to extract a shorter visible run. Freeze ρ_a(X) as one operand to obtain a shorter visible run for c=b {a}ᵐ. Show by induction on the successful length that any head-visible p either reduces to U or, on arbitrary z,y,w, gives z with at least one operand. K and U a have the latter property. For p=U a b use the induction on a and c. With a of the latter kind, evaluate the word backwards. D supplies an operand and L loses at most one. Nonnegative prefix balances ensure at least two operands are available before every L when starting at r+1. If a reduces to U, descend through each block Lʲ Dᵏ using the initial two copies before the third argument. The previous input should receive at least two operands. Test that a reducing to U is sufficient, with no congruence at raw program equality. Also test which parts of this induction allow arbitrary one-letter subtrees.

This invariant would exclude the two-operand bare projection required by closed β. Equality, negative balances and m=0,1 require separate checks. Test the criterion against raw head computations independently. Keep successful naked reductions distinct from exposing the right head with residual operands.

### Bare projection when the word has nonpositive balance

Let score(w) be absent if a prefix has more D than L, and otherwise the total #L−#D. For absence or zero test the stronger statement that each old p exposing bare X on p X with an old stack either reaches K or U or has empty stack. K gives the depth on a prefix with defined score. The first unmatched D permanently blocks a bare hit. In the zero case replace the compound argument by X. First freeze the argument to obtain a shorter head trace, then use closed β head exposure to know that the terminal X is bare. An empty-stack hit by the operator a in U a b X acts as identity, so every D leaves an operand and prevents a bare hit.

It remains to exclude bare hits by ρ_U(X). Every bad word begins LD or contains DD. An initial LD supplies X-headed terms to U. For DD, with at least three operands supplied at each U step the subterm through the first DD retains three internal operands and has only U and X as internal leaves. Check m=0, r=1 separately by proving a stronger invariant on intermediate prefixes. All arguments concern grouped head steps. Keep the closed projection and its proof by β alone explicit.

### Dropping the balance bound by testing closed exchange

A high gain on a trace may produce arbitrarily many K layers without giving a basis. For the network in C061, call p returning if for every z and arbitrary prefix l there exist t and s such that p z (l ++ t) reaches z s. There is no bound on the additional operands and none on the residual s. This property composes, since a second required extension can follow the first by lifting the first trace.

Try to prove that every visible old p reduces to U or is returning. In U a b, extract a and freeze the middle operand for c = b P₁(a) … Pₘ(a). Returning c delivers that operand. If c reduces to U then a receives the usual list, and a returning or reducing to U gives the first or second slot. Both start at the middle operand. When a is returning, the word delivers z by ordinary composition, irrespective of weights. When a reduces to U, C061 already supplies this conclusion for a final D with two leading copies, or for DD(D|LD)* with bare lists. Thus all those endings should fail even for total d > r.

For the contradiction use the closed representative of λx y.y x. It is visible on X K F. It cannot reduce to U because on X F the latter is partial. It cannot be returning since the same X F stops at F on every extension. Check this in Lean by the literal substitution on the two names.

For a further extension let all leading P be arbitrary trees, m ≥ 2. Permit arbitrary right multipliers inside the middle word, retaining literal L throughout. With a reducing to U and at least two internal operands, a visible run to X must ignore every external control. Each step of U A B y supplies P₁(A) and P₂(A) before any mention of y. Formalize by following the first two operands through a trace, treating a as a single node which may take several steps to U. Induct on the actual successful trace, so no normalization of the internal calculation is required. Test with nonterminating controls and counterexamples without that self-contained prefix. Separately assess whether nonliteral left multipliers are possible.

### Concatenating sections of a word

The first count-free proof built with a literal first trailing a. To include a first trailing coefficient H(a) instead, generalize its interface. Let a section act by a positive number of L steps all with the same H(a), then D with any tree over H(a), and optionally further D steps with arbitrary a-trees. When H(a) is returning, the L steps compose. If H(a) reduces to U, the first two slots of the section after its first D are protected. Extract the section by itself from the visible computation, and freeze its whole input as X. This yields a no-longer successful trace for that section. The same extraction and freezing at the innermost L yields a trace for H(a) X. Thus any section's H(a) may serve as the first trailing coefficient, even when other sections use different coefficients. Check whether the extraction at the section can be done without treating an applied expression as an operator which is old.

### Separating the two open tests

To test whether the count-free obstruction says more than projection bounds, put J=r+2, m ≥ 2 and r ≥ 1. Try U a b x = b {a}ᵐ ((aᴶ x) a) {a}ʳ. SingleEnding should exclude this rule even though the total is r+1. Write M=m+r and W(a,b)=U a ([m]b). Set Z_i(b) to i iterations of W(K,−) applied to b. Then Z_i(b)x gives b ([(r+1)i]x) with ri more operands. Thus E_h=Z_(h−1)(K) realizes projection depth h≥1, and Z_M(U K) should give identity. Expose the binder for every closed representation.

Also test exchange with f an older name. The program
Z_(r+1)(W(E_m,W(U f,E_((r+3)r)))) should give x f on input x. The first middle operand has Jm−1 additional K layers, so the resulting depth is (r+1)²+Jm−1 = JM. The outermost D on the second middle operand supplies a final control. This appends JM operands followed by f. Verify these conversions under explicit binders, using J≥3, and check the elementary arithmetic including m=2,r=1 directly. By SingleUniform.two_tests, open composition must then fail despite the availability of every closed projection depth and open exchange.

### A different way to keep track of the third-copy block

Test U a b x = b (a x) ((x x) x). An induction toward a bare projection obstruction needs to account for two uses of a X. A hit on a bare X from U a b X cannot come from R[X] = (X X) X. If the successful copy of a X itself must act as K, then the first hit on any copy of a X is the selected one, and b Y F E must reach Y with just one residual argument. Here Y is a fresh name, F replaces R[X], and E is the original stack. Conversely a one-operand hit of that form can be made bare by U K b. A first extra case is that b = U t s. If t = K again this suggests testing p X {F}ʲ E →* X with j residual operands for arbitrary j. Require E to consist of just one operand and use an inert replacement for it.

Before formalizing, look for counterexamples with actual active input stacks. With no prescribed F, arity one is already too loose. In particular U U (U (K K)) sends X to X R[R[X]] with no extra operands. For j ≥ 2 the block R[X] itself may be selected. If the test fails for large j, replace it by a cost on the number of consecutive inert inputs, allowing the residual count to differ from j. Distinguish the initial closed problem from any stronger assertion about arbitrary active operands.

### A single D before the last run of L

A reader proposes the following exclusion for bare lists and m ≥ 2. Assume a D occurs, the word ends in L and its last D is immediately after an L. Now F denotes the name passed to the closed exchange term first, X the second. An application p q is allowed when its parts are allowed and, if q can reduce to F, p cannot reduce to X or U. Also allow every atom, any term reaching head X with at least two operands, and any term reaching head F after some number of extra copies of X. These last two alternatives are stable under appending arguments by SingleHead.later_ap and by head determinism.

Check preservation under every grouped step, with the conclusions under double negation to avoid deciding head termination. At a U redex its first argument a cannot reduce to bare F. For a reaching X, a D gives at least two operands. For a reaching U, the only obstacle to validity through a string of L steps is an iteration on v reaching F. The following D should give eventual head F via SingleLastD.both. If that D immediately follows L, the resulting term is also partial, as are all later L steps, hence never bare F. For other a, each L is allowed directly.

Put R=ρ_a(z)=a y, c=b {a}ᵐ. When R reaches F and c reaches X, c R a already gives two operands at X. When R reaches F and c reaches U, c R a X supplies a with an initial argument R, forcing head F by selective replacement of y. In all other cases c R a is allowed by regular application. Try to exclude both closed exchange and open composition. Test double D before the last run of L separately. A possible positive construction there makes the distinction material.

### Multiple D before the last run of L

Take bare lists with m ≥ 2, r ≥ 1, w ending in DD followed by k ≥ 1 copies of L, read from inside out. Assume prefix balance with d = J−D > 0, J the number of L's and D the number of D's. A proposed sufficient condition is d > r. Try to prove the stronger equivalence to a single inert probe with J(n−l) > D+r on n copies of a fresh name with l residual operands, and to unbounded closed projections. K suffices in the proposed range. Test necessity by the closed projection at depth D+r+1. No decision in the remaining range follows without a bound on successful probes.

For sufficiency first amplify a successful probe as in SinglePump. An action consuming l+g to l operands, with arbitrary input and arbitrary operands, can be lifted to consume any surplus stack. The word on this action consumes l+Jg−D to l since every prefix satisfies the weighted balance. Write W(a,b)=U a ([m]b), so W(a,b)x gives b ρ_a(x) with r further a's. Iterating W(a,−) around the action increases consumption by Jg−D−r at each step. Use a multiple of r to align as before and iterate W(K,−) to obtain arbitrarily deep projections. A sufficiently deep projection E supplies a positive downward shift on appender lengths via W(E,−).

To produce the complementary upward shifts put M=m+r and σ(x) the action of the prefix through DD with a=U. Check by induction that σ appends some fixed number t of operands to x with no external trigger. The auxiliary induction tracks p p p and p U y for p the action of each word prefix, and uses the two leading copies twice. The last k L's give U^k σ(x). For V=U P, ρ_V(x) on one further input exposes x with 1+JM+D operands, the first two P, the last P. Test W(U,W(V,A)) on an appender A of length n. Take P=U^k U or U. The first two P's peel U^k. The two gains should differ by exactly one, since the bare U consumes one extra argument. The same formula with A=K supplies a seed. Use SingleShift.both for each positive shift and deduce period one. Now W(E,A) for sufficiently deep E and suitable A gives every projection depth.

To finish, check W chains explicitly. With coefficients E_h then n−1 identities and terminal receiver b, a chain C(n,h,b) delivers [Jh−nD]x with nr further arguments. For l ≥ 0 take C(J−1,M+D,W(U f,E_(Jr+l−1))) to realize delayed exchange L_l(f) sending x with l extra inputs to x f. A selector [M]p and any trigger turn U z into p z. Thus W(U,L_(l+r−1)([M]p)) passes U^(k−1)σ(x) to p after l extra operands. Each further C(J,D,−) with a delayed receiver can remove another U, giving delayed passage of σ(x). Repeating that passage J times after C(J,t+D,−) gives Q_l(p) sending x and l extra inputs to p x. Leave one U on the innermost receiving operation instead, using W(U,Q_r(p)) for k=1, to give G(p) sending x to p (U x). Finally take a=L_0([M]Q_(J+D−2)(g)). Then G(W(a,Q_r(f))) sends x to f(g x), since ρ_a(U x) provides the selector followed by J+D−1 other operands. Check each open test under the literal old-name hypotheses of SingleUniform.two_tests.

### A probe with arbitrarily high gain for every final multiple D before L

Two independent constructions adapt C057. Test a hybrid using only one two-operator phase and an arbitrary prescribed prefix of an appender. Keep physical m ≥ 2,r ≥ 1, a balanced word of positive total d, ending in DD and k=j+1 copies of L. Let M=m+r, B=M+r, C=JM+D+1, α=2(M−1), t the length added by σ from SingleWordStock. Aim for an old p of action n to C with J(n−C)>D+r. Then use SingleWordDepth.deepen and SingleWordOpen.sufficient.

For a fixed appender A write S_A for its list, and expand S_A^w in letter order with S_A per L and A per D. Prove that ρ_(U p)(x) on y appends C slots beginning p,p and ending ρ_p(y),{p}ʳ. Then H(p,q)=W(U p,U q) is a fixed appender of length h₀=C+B−1 starting in p,p. Use the two consecutive shifts from C065 on A while protecting its suffix after one trigger. Their prefix gains are consecutive. To erase f ≥ 1 entries, apply d−1 shifts of suitable kinds then prepend enough K stages to erase exactly the enlarged initial f slots. The tail length depends only on f and the old length. This Cut uses a β equation with a trigger. The resulting appender is fixed even though some erased arguments may depend on its input.

Hence we can choose an arbitrary desired prefix of a fixed appender, whose total length is independent of the prefix values. Use H(K,K) with its first slot reserved as dummy. To prepend c replace A by Cut_(C−2)(W(U c,A)), leaving one new dummy then c before the old tail. Finally apply Cut_1.

Write R=Uʲ U. Choose A_s of length s beginning R,R, by W(H(R,K),E) with E an appender of variable length. Let P=[M]A_s. The single phase U,U P on a trigger applied at x gives U^(j+1) σ(x) P P with C−2 further operands. The first two become A_s applied to Uʲ σ(x), thus the new count is s+αj+t+C−2. Use 2d−1 shifts on the C065 seed E to arrange db=C−r−1+s+αj+t+C−3 with b positive odd. The distinction between s and the length of E matters.

Choose a fixed appender L with prescribed prefix c,c,e,{K}^(M−3),y,p,{K}^(B−1),v,K. Denote its length by h and put V=U L. Set N=Jh+D+B, u=M+2, i=N+u−1. With an arbitrary term U Z, use b K stages then the phase then V. This produces an appender T with list S = S_L^w,{Z}ᵐ,ρ_Z(L),{Z}ʳ,{L}^(r−1), of length N. The corrected count erases exactly the slots in front of ρ_L. For F=U T require F V z, F (U P) z, F U z and F K K all to give F for every z. Set

    c=U ([i+2M−3]K), v=[h+N+2M−2−i−2]U, y=[N+M−3+s]U.
    m=2      p=[N−u+2M−4]U, z₀=(J+1)N+D+r.
    m≥3      p=[N−u+m−4]H([N+h₀+B−2]U,K), z₀=JN+D+h₀+r.
    e=[z₀+M−4]U.

Check the selector c on a stack beginning c by two U steps. It selects slot i, erases the successor and leaves the rest. T T uses p, T L uses v at u+B in the last S_L, T P uses y after the M erasures, and F K K uses e on a list beginning with S after K fires. All reset computations must preserve the final T literally or by congruence.

Finally use the chain g, a copies of K, U, b copies of K, U, U P, V with receiver U and g=U ([N−B](U R)). Choose a positive odd and large enough. The first stages leave U Z with Z=Uʲ ([ad−t]ρ_g(x)). The control sequence before the g's consists of even-length blocks of pairs, with K always paired with K. After the resets the first g and one more argument expose T on [N−B](U R), with the first two Z's selected, leaving Z with B+3M−2 operands starting R,R. Use SingleWordStock.powers to gain αj and leave ad−t+1 arguments in total, counting the other r+n−2. Thus n=ad−t+3−B−3M−αj+2−r and the result has head x with C operands. Check r=1, m=2, j=0 and independently exercise all four resets and exits. Combine with the three other endings and the score check as a Boolean decision for all bare-list words with m ≥ 2.

### Which short leading lists still obstruct exchange?

Use bare words with m ≤ 1 and r ≥ 1. Test the following sufficient negative criterion. Start with LD, or an arbitrary prefix ending DD followed by LD. From there append single L or LD pieces in any order. At m=0,r=1 allow instead any prefix ending with a run of exactly two D's, then the same optional pieces. A final DD already fails closed exchange by C062. In all other cases aim to exclude both closed exchange and open composition. No balance assumptions.

Adapt the validity proof of C064. For a reaching U, an arbitrary prefix on a valid input either remains valid or is a whole word applied to some input reaching bare F. Thus DD restores validity using SingleSeed.holds or SingleHeat.holds on that word with two extra D's. At m=0,r=1 a final LDD also reaches partial U by one U call, so cannot reach bare F. Otherwise take a subsequent LD. For any valid p, a p a is valid by the ordinary rule unless p reaches F. In that case SingleWordTest.suffixZero or suffixOne supplies the late alternative. In either case it reaches a partial U. From a valid nonbare result any next L or LD produces another such result. At X start with the last D and argue as in C064.

For a body ending in LD the middle has the form R=a y a. Extend the pairing argument by selective replacement of **both** operands in a y a if it hits. In U R a X the first two operands supplied to a are headed by R, so the call hits. Keep this step distinct from the case ending L and from a final DD. Use the same closed and open tests as C064. Check the grammar and all endpoints independently including LLDDL at both (0,1) and (0,2), LLDL and LDLL.

### A uniform converse from one gain with one leading copy

Test the whole bare m=1 family, r≥1. Use the C061 prefix and total balance check, C062's final DD exclusion and C067's LD obstruction. For every word passing these tests and containing D, aim to prove equivalence with the C065 probe J(n−l)>D+r. This includes words ending in an isolated D. Thus d>r would suffice throughout. No conclusion for arbitrary trees on the repeated letter.

At a=U strip the prefix through the last DD if any. That prefix H exposes x with a fixed t extra operands without any trigger, by SingleSeed.holds on the marked input. Indeed it starts internally saturated and every U step supplies at least three operands. There is no K. Delete the two arbitrary inputs and transport the raw path through SingleProbe.Matches. This also works at m=0,r≥2. Use H(x)=x,t=0 for the empty prefix.

The remaining word is a sequence of A(v)=U v and B(v)=U v U, starting with A, interpreting each LD as B. Each layer T over v has a selector T ([b]p) on ε further operands giving p v. At A take b=M and ε=1. At B use ε=0 since B(v)y gives ρ_v(y) v ρ_v(v) {v}^(2r−1), and take b to be one less than the resulting length on y. Induct along the sequence. At A, applying the whole word at U v on a trigger adds JM+D+1 operands starting v. At B, use the fixed length on y to repeat in any word. At k=0 terminal D, the whole word at U v already adds JM+D on an empty stack. In both shapes the last added slot at the required number of triggers is v.

Compose selectors [b](U p) to remove all layers down to U H(x). Each use replaces 2+ε slots by M+1 starting p, gain M−1−ε ≥ 0. End with K or [M](U K), gaining r−2 or r−1 in every case. This simplifies the boosts of the earlier argument by treating r=1 and r>1 uniformly. Use the consecutive shifts from two W stages, the seed W(U K,U K), and the downward shift from deep projections to obtain all depths using C065. For L endings delayed exchange uses the old J−1 chain. For D endings instead use d−1 boost pairs of suitable gains (zero triggers), K stages before, U f after, projection receiver erasing all controls. Leave one final f. With delayed exchange and packing, one step of peeling now works on either A or B. Obtain every delayed pass to H and U H. Repeat H exactly J times on [Jt]x to obtain passes to x and U x, then C065's composition plus C047. Check closure, both endpoints, arbitrary r including one, and the exact gain criterion. Next test if the probe exists automatically.

### Is the one-leading projection automatic for words ending L, r≥2?

Use C068. Take physical m=1,r≥2, d=J−D>0, nonnegative prefixes and the checks, D≥1, last letter L. Seek unbounded closed actions. Let M=1+r, B=M+r, C=JM+D, one less than in C066. Call the penultimate value of the mixed sequence Z(x), so ρ_U(x)=U Z(x). Set n₀=C−r, N=Jh+D+B, h the length of a fixed appender L*.

Use the consecutive shifts of C068 to cut any positive number of leading entries from a fixed appender as in C066. Start with H(K,K)=W(U K,U K). At terminal L, W(U q,A) with one dummy from A as trigger gives C+1 slots ending in q before the old tail. Cut_(C−1) leaves a dummy then q, and Cut_1 after all prepends removes the dummy. At terminal LD no dummy is necessary as C slots end in q without a trigger. Choose the total length before specifying the prefix.

For terminal L use Φ_P on n₀ operands, yielding x when started at [db]x for odd b. Use [M]E for the innermost selector in OneRamp, E=H(K,K) with 2d−1 shifts. For E length s choose among 2d consecutive values to arrange db=n₀+C+g−2+t+s. The outermost P must be [M]Q with Q increasing length on one trigger by l, either Q=E with l=s if there is just one A, or Q=U p with l=M otherwise. Choose old R so Z(x) R on B+3M−3 further operands gives x with a fixed e operands. If only one A take any R since Z(x)=H(x), otherwise use OneRamp.lift on the shorter sequence and the final [M]K selector.

Set V=U L*, T=ρ_V(Φ_P([db](U Z))), F=U T. Then T appends S=S_(L*)^w,Z,ρ_Z(L*),{Z}ʳ,{L*}^(r−1) of length N. Prescribe the following one-based slots in S_(L*). Choose u=2M+6, i=N+u−1, t₀=JN+D+B, h≥u+B+2. Use c=U ([i+2M−3]K), λ(n)=n−i−2. On n operands starting c two U calls and padding select slot i and discard the successor leaving n−i−1. Set

    1,2          c
    3            e₀=[t₀+M−4]U
    M+1          y=[N+M−3+l]U
    u−M,u−M+1    α=[λ(t₀+M−2)]U
    u            p=[λ(2N−1)+r−1]U
    u+B          v=[λ(h+N+2M−2)]U

At F K z get T {T}ʳ and apply T T through c on S,S[2..]. The p selection leaves [r−2]U, returning F. At F U z get z on S^w,T,ρ_T(T),{T}^(2r−1) with t₀ operands. At z=K, c receives e₀ first then e₀ on t₀+M−3 ending T gives F. At z=U the second c receives c,ρ_c(e₀),{c}ʳ and the old stack from position 4, t₀+M−2 inputs. The second S begins at N+1 or N+2 in S^w by balance, so c selects α. For F (U q) z get T q on 2M−1 further operands ending T. At q=P the M erasures give Q on y, hence y has N+M−2+l operands ending T. At q=L* the stack before selection by c is S_(L*),S[2..] and the extras. Slot i selects v and returns F.

Take g₀=U ([N−B](U R)). Use receiver U and coefficients g₀, {K}ᵃ, U, {K}ᵇ, U, U P, V for arbitrarily large odd a. Thus Z=Z([ad]ρ_g₀(x)). The reversed control blocks up to g₀ have even lengths in pairs of blocks. A first U meets U or K. Others permit any partner. On g₀ and one trigger select Z after N−B slots, giving Z R with B+3M−3 more and thus [ad]ρ_g₀(x) with e. Choose n=ad+3−e−r so e+r+n−2=ad+1. This gives x with C+1 operands. Check a full raw execution, α positions and both kinds of Q. Test r=2, d=1 and both second letters.

### One leading copy and a terminal LD, r≥2

Suppose the C068 checks pass. Use the final-D action without a trigger. Aim to prove an unbounded gain with a fixed residual C=JM+D, M=1+r and B=M+r. The following controls avoid a special construction at r=2.

A letter A=U(v) acts on a selector and one trigger with M+1 operands ending v,v. A letter B'=U(v)U acts on a selector alone with j=Jq+D+B operands ending v,v. Here q=M after A and q is the preceding such width after B'. The length follows from C068. Use j=M+1 for A. The two controls are U([j−2]K), U([j−1](U p)). Widths are at least two apart by the modulus J and the gap from M+1. Bound them by a computable function of w.

Let a state F be stable if it returns after K with every partner, U U, and each of those controls with every partner. Build an operation x↦f(x) by sending it to any old receiver, with the guarantee that a stable state reached by the receiver persists. Use composition. Each C068 phase pair adds s or s+1 arguments (s=small). The selector may be chosen with outermost [j−1](U p) matching the final B'. Thus the two blocks always return the state. Get Pad(n) by choosing 2d−1 phases to make n plus the cumulative increments a multiple of 2d, then using the corresponding even K run in front. Similarly get any single allowed coefficient followed by Pad(n) by choosing an odd K run. In reverse control order this yields K blocks then copies of one coefficient. A U in first position can only meet U, even when r is odd. In particular there is no F U K requirement on the third slot.

After Pad(t) and U the first A stores x exactly. Inductively remove every higher layer with the K control after Pad(C−2) for A and Pad(C−1) for B'. There are two or one final copies of the selector. For the removal of the second layer only, the other control can give U p (U x). This implements First(x)=U x and Last(x)=U L* (U x) since the final B' ensures at least two layers.

Program an appender L* of length h as in C069. For Z=[a]ρ_g(x), A*=[h+2M−2](U Z), Y=U A*, T=U L* (U Y), F=U T, obtain T by g then Pad(a), First, Pad(h+2M−2), First, Last. Acting on y, T gives L* Y ρ_Y(ρ_(L*)(y)) {Y}ʳ {L*}ʳ. The initial slot c=U Q sends L* Y to U Z by two U calls. Hence T writes

    S=(S_(L*))^w, C operands of ρ_Y, Z,ρ_Z(Y),{Z}ʳ,{Y}^(r−1),{L*}ʳ
    N=Jh+D+C+3r+1.

Choose u at least the largest width plus 2M+6. Prescribe c,c,α,α,p at the same positions as C069. Slot three is free because U in first position meets only U. Prescribe at j−1 and j respectively [N−j+2M−2]U and [N−j+3M−2]U. Check all returns via the same selector and first two copies calculations. Exit g=U ([N−3r−1]K) selects Z on 5r slots after erasing the successor. Include r−2 remaining copies and n=a+2−6r external operands. Result x with C operands. Check literal controls, notably r=2 and r=3. Combine with C069 and the C068 converse to decide the entire m=1,r≥2 family.

### Single controls for one copy on each side at total one

Try to remove the last projection hypothesis in C068. Take physical m=r=d=1, D>0 with all checks. The mixed sequence is one A followed by any number of B′. Let δ flag a terminal D. Attempt the two-state construction below for both endings. All slot numbers here start at one.

Set C=2J+D, s=C+3, H(p,q)=W(U p,U q). Each H appends s entries beginning p and ending q. The C069 cuts prescribe long arbitrary prefixes. With p fixed, operation lists using just K,U,H(p,q) can form First(x)=U x and f x for any closed K,U application tree f. Pad by the prefix count t then use U. Each B′ layer of width j is removed by Js+D−2 copies of K and H(p,[j−1]K), appending [j−1]K,H. To give U x the selector [2]f and one trigger at terminal D use the same count then H(p,[2]f). At terminal L use two separate applications of Js+D−1 copies of K then H(p,q), leaving q each time.

Use L,L′,A for three fixed appenders of lengths h,h′,a. V=U L, R=W(V,U), Y=W(L′,U X) carries an arbitrary X. Its list is S_Y=S_(L′)^w,X,ρ_X(L′),X. Write n=Jh′+D+3, P=Jh+D, Q=Jn+D, W₀=Q+a. Prescribe slots to give ρ_L(L)=ρ_L(V)=[2]U, L Y=A, Y L=[2]U and v S_Y^w S_A = U for v=L,V,[2]U. Thus U Y c v gives U Y for each c,v among those three. Also U Y L z gives z S_Y^w S_A Y on arbitrary z.

The states are G_i=U Z_i V. At terminal L take Z₀=W(L,U Y), Z₁=U L (U Y). Their lists are S_L^w,Y,ρ_Y(L),Y and S_L^w,S_Y^w,S_A,Y,L. At terminal D take Z₀=U Y L with list S_Y^w,S_A,Y and Z₁=U Y. They satisfy Z₀ L=U Y, Z₁ L=U Y L. Transformation Z↦ρ_V(Z) changes i to i+D modulo two. At L, apply to z to give Z L then C−2 intermediate controls from L,V,[2]U ending L, then ρ_L(z),L. At D there is no trigger and C−1 intermediate controls end L. Carry the actual transformed Z with its appender or partial action, avoiding any inference by η.

In state i the list B_i at G_i starts with the expansion of ρ_(Z_i). It ends in the list of the corresponding terminal L state followed by Z_i. At D for i=1 the expansion of ρ_(U Y) starts Y,ρ_Y(v),Y with v=Y or U Y. Set lengths T_i as follows.

    L    T₀=(J+1)(P+3)+D+1, T₁=(J+1)(P+W₀+2)+D+1
    D    T₀=J(W₀+1)+D+P+4, T₁=C+P+W₀+3.

Use the following table proposed in the independent argument. In Lean prescribe A through 55, L through 70, and L′ through k+3 in both cases. Indices L_i,M_i,A_i refer to the entries of those lists.

    b=60, q=20, j=30, z=b+s+10, k=C+P+z−3
    p=[b+s−1]K,
    F_0(m)=[m−2]H([14]K,K),    F_1(m)=[m−3] (U ([11]K)).

    L_1=U ([q−1]K),                  M_1=U ([j−1]K)
    L_2=M_2=[b−1]K,                  L_3=M_3=K
    L_(q−2)=L_q=[h+P−q+2]U,          M_(q−2)=[n+h−q]A
    L_(j−2)=[n+h−j+2]U,              L_j=[h+W₀−j]U
    M_12=[n−11]R,                    M_15=[n+s−17]R
    M_(b+3)=[W₀−n−b−5]U,             M_4=[v−1]K,     v=Q−n+48
    M_(50+δ)=[W₀−v−3]U,              A_50=[a−51]U
    L_(q+3)=[b−q−5]K,                M_(j+3)=[b−j−5]K.

The last two entries Y,Z₀ allow F₀ to obtain R Z₀ through M₁₅. The last three entries Y,L,Z₁ allow F₁ to obtain R Z₁ through M₁₂. K,U,H(p,q′) for arbitrary q′ reach slot b and discard its successor when the list starts S_L or S_Y.

For ending L both states initially have S_L. Put

    L_b=[P+20−b−2]K,   L_16=L_17=F_0(T_0−P−21),    M_20=F_1(T_1−P−21).

For ending D, i=0 starts S_Y. Put M_b=F_0(T_0−b−1). For i=1 put

    M_(b+s)=F_1(n+T_1−b−3),     M_(j−2)=[2n−j] ([k−1]K)
    M_z=F_1(T_1−C−P−z−1),       M_(k−1)=M_k=[Q−n−k−1]F_1(T_1)
    M_j=[n+Q−j]F_1(T_1).

For L the b selector takes B_i[P+20]. For D and i=1, Y Y=[k−1]K so ρ_Y(Y) selects M_(k−1) or M_k, and ρ_Y(U Y) selects M_j. Both give F₁(T₁). Hence B₁ starts Y,F₁(T₁),Y up to conversion. U reaches F₁(T₁) directly. K reaches M_z by Y Y. H reaches M_(b+s) by p. Thus each ordinary control returns R Z_i and the state advances.

Choose E=[n−3]K and g=H([T₁+s−3] (U E),K) at L or H(E,K) at D. Exit G₁ g reaches X with e=4 or s+T₁−1 respectively. Start with g then an arbitrarily long K run of length c. Set X=[c]ρ_g(x). Build Y via First, K, and application of U L′. Apply First to get U Y and at L additionally apply U L. Use R as receiver. Choose c so the controls before g are odd in number. Including the first transition from R there are evenly many, returning to state 1. Taking c−e further operands leaves x on Js+D, sufficient by C068. Check transitions, tails, control parity and both exits with direct head programs. Preserve cap events as UNKNOWN.

### No leading copy, two trailing copies and an initial LLD

At physical m=0,r=2 test the proposed extra obstruction for every word beginning LLD, with no DD, ending L. Try to exclude closed exchange and open composition. Here F is the payload, X is the other name. A hit means reaching head F by deterministic grouped head steps, with no additional input. On a path to bare X or U we can replace any marked hit subterm by an arbitrary tree. Replay head steps inductively, since facing a marked node would force head F. Use this for arbitrary lists of hits of a given length.

Extend the validity predicate of SingleValid by backwards steps, a partial U whose contractum is valid at every input, and U (a v) a when a reaches bare U and v reaches bare F. The latter partial term is needed when the first two L letters meet the first D. Check stuck inversions, preservation, both readbacks and absence of any principle of η.

Write B=a v and Q=ρ_B(y). An arbitrary z makes Q z reach y with N=2J+D+1 hits, each reversed L replacing a trigger with ρ_v(trigger),v,v and consuming every D insertion. Also Q alone reaches a partial U. The special partial term on y reaches y on N hits followed by ρ_v(Q),v,v,Q. If a prefix of length at most N+1 with any hits can reach X or U, replay to this prefix. The next two hits suffice for a large X head or an eventual F head. At length N+2, the X case has v,Q left. The U case gives U v Q and its contractum at every input returns U by replay on N+2 hits. All other prefixes can be built by ordinary valid application. Also Q is then valid since its contractum under its exposed final argument reaches y on N hits. This leaves only the ordinary pairing with the first trailing a, where a is assumed unable to reach bare F. Use double negation at the decision points, with no classical choice. Match the resulting grammar against an independent direct word test, check raw traces with caps treated as UNKNOWN and use nearby positives to test the boundaries.

### Decide the zero-leading case with at least two trailing copies

Use physical m=0, r≥2. Aim to prove that the three checks of C071 plus rejection of C072 at r=2 decide all literal words. First isolate an exact projection criterion. For all-L words use SinglePowers. Assume D>0, every prefix balanced, d=J−D positive, no terminal DD and no initial LD after stripping through the last DD if present.

Spell the stripped prefix at U to get σ(x). Its t-slot action follows from SingleInternal, with t=0 for the empty prefix. The remainder v consists of the layers A=L, B=LD starting A. At U they mean A(x)=U x and B(x)=U x U. Thus V(x)=ρ_U(x)=v(σ(x)). Write λ=1 at terminal L, λ=2 at terminal LD, f(p)=[λ]p, P=Jr+D. On one trigger (none needed at terminal D), ρ_(U p) supplies P additional operands, ending in p. If p=f(q) then the first entry is q up to conversion.

Any nonempty prefix h starting with A has an increment q. With y and n further inputs it gives y on n+q inputs, n≥1 at A, n≥0 at B. At A, q=r. Write Q=ρ_h(y). Then

    B(h)y = h ρ_Q(h) {Q}^r {h}^(r−2).
    width = 2r−2+λ+(J+1)q+D.

Indeed ρ_Q(h) reaches Q on λ inputs. Q on any nonempty list increases the count after y by Jq+D. The same holds with no trigger if the word ends LD or h ends B. At r≥3 the last slot of B(h)y is h. At r=2 take y=[Jq+D+λ]p. Q has the action of f(p) on one trigger, so ρ_Q(h) gives p. For reset controls use the actual Q with this action, or prove Q=f(p) under its exposed last binder when h=U c and the word ends L. Never infer conversion merely from an applied equality.

Peel a noninitial A with [r] (U f(next)), consuming three operands and supplying next plus r copies of f(next). At B with r≥3 select the last h by [width−1] (U f(next)), using one extra trigger and supplying the same list. At B with r=2 use the preceding selector y, replacing one entry by next,Q,Q. At the first A(x), [r−1]K or [r]K leaves x with two or three operands consumed. Also [r−1]U gives U x x at cost two. Starting with three or more entries suffices. Write δ for the nonfinal increase. At A it is r−2. At B it is 2 for r=2 and r−1 otherwise.

The stages U,U f(selector) give consecutive positive net increments P+δ+t−3 and P+δ+t−2. One trigger suffices, none is needed at terminal D. Iterating and preceding by a run of K's realizes Corr(n) consuming n arbitrary inputs for each n≥1. Choose d−1 pairs with a mix of the two increments so n plus their total is divisible by d. Corr(0) is empty. All controls at the receiver have form K,U,U p. Use this also for cutting prescribed lists with lengths determined before choosing entries. A deep closed projection supplies the downward shift. Consecutive increases give all appender lengths and all projection depths as in SingleOneDepth. For delayed exchange insert Corr(P+δ′−1),U p with δ′=1 at L and 0 at D. A projection at the receiver consumes the controls and arbitrary extras leaving exactly δ′ triggers. This gives x p.

For open composition, select σ(x) from V(x) with a fixed number of additional slots and hand it to any older term p. The endpoint A uses [r]p and one trigger. From any noninitial A, use delayed exchange on the next layer. A B at r≥3 selects its final h. At r=2 a B can pass to its predecessor whenever the latter admits selectors with arbitrarily large extra counts. The first B immediately after A is special. At terminal D, Q can be any older term by taking y=[P]Q. Choose Q to be a delayed exchange supplying [r]p, and enough external operands that ρ_Q(h) leaves h on that selector and one trigger. At terminal L an earlier DD leaves a literal h=U σ(x) in the expansion of ρ_h, which can be selected and supplied with a delayed exchange. Without DD a first B immediately after A is exactly the C072 exclusion.

Use an appender with arbitrary initial selector to send V(x) to g(σ(x)), followed by f, after consuming surplus via the delayed action. Correct the input to absorb σ. Use SingleUniform.two_tests for the closed conclusion. Seek literal independent controls for both endings, each count and the two special selections. Keep capped probes UNKNOWN. Test the automatic gain separately.

### Supply the projection in C073

Goal C074. For every mixed word satisfying the first three tests at m=0,r≥2, construct a closed K,U tree with strictly sufficient net gain. Even the C072 negatives should have all projections. Only invoke C073 sufficiency after checking them separately. Use a bounded literal head evaluator with independent startup, controls and exit checks. Scope of the theorem remains literal copies and a single path.

The following is the ordinary route before formalization. Use zero-based slots throughout. Keep the definitions from C073. Each inner sequence of stages has a list of closed controls, each K,U or U p. The initial appender g is separate. The selector controls produced during peeling can also be actual Q terms. For every receiver b there is a closed program sending x to b on the transformed x, then the control list. Stage lists concatenate in reverse order at the receiver. Program Corr(n) as above to cancel n slots, including 0 by the empty program. Its list length depends only on n and the rule. In particular at a final LD one may put p after x by Corr(C−1),U p.

Prescribe any finite prefix on a fixed list appender L. Use W(U K,U K) for the initial appender. At terminal LD, W(U p,A) with A an appender gains C slots ending p ahead of the old list. Prefix Corr(C−1) to keep just p and the old list, leaving fixed controls at the back. At terminal L keep one dummy in front, consume it as trigger and use the same cut to keep a fresh dummy and p. Finally cut the dummy. Thus choose widths in advance for L and a second appender g, then fill slots using those widths.

Mark a prefix α of one or two copies of v, possibly empty. From Y build by stages F=F(Y) such that F z gives z with N slots starting with the list of L and containing Z=α(σ(Y)) at position u. The rest need not be independent of z. Write W₀=JN+D, H=W₀+N+r. Then G=U F F sends any z to z with H slots E. They start with the programmed list, contain it again at W₀, end F,F, and E_(W₀+u)=Z. Keep at least three slots after Z. The following controls restore G.

Take a large a, above the initial selector bounds specified below by at least 2r+10 and additionally above them by n when the startup has special width n. Prescribe through position a+4. Set

    E₀=[a]K,    E₁=[H+r−4]U,    E_(a+2)=[H−a−6]U.
    E_i=[H−i−4]U,   i=a+1−r, except in case III.

At K the head E₀ selects E_(a+2) erasing the following slot. At U, E₁ receives H+r−2 slots. At U p, E₀ now has H+r−1 slots and selects E_i. In each case U receives exactly F,F after the skip. Also reset the f(p) controls for each prefix selector p with endpoint [r−1]U. They have shape [c]U or [c] (U z). In the former case j=c+1 and in the latter j=c. Put E_j=[H+r−j−3]U. The positions are ≥3 at terminal L and ≥4 at terminal LD. The bound on c is taken over all nonempty prefixes of v before choosing a. Where r=2 gives Q instead of f(p), use the applied equality with the first control, with no η.

Append Corr(t),U after the stages constructing F and use receiver U f(selector) with the selector of v ending [r−1]U. Thus v(F) receives its selector with 2r−1 controls, each U or f(selector). The peeling rules in C073 expose G with only resetting controls left. This also consumes the controls of all earlier stages except g, including an arbitrarily long run of K's.

I. Final L with k≥1 terminal L's. Apply U to Y as a stage, giving U Z with α omitting the last A of v. Append Corr((J−k)r+D),U L. On one trigger z the final transform after the cut supplies k iterations of ρ_L on z and rk slots L. This gives z on k copies of the emitted word list of L, then ρ_Z(L), r copies of Z and rk−1 copies of L. Hence N=k(Jh+D)+r(k+1) where h is the width of L. Mark the first Z.

II and III. Final LD. Apply U,Corr(t),U to Y to get vv on σ(Y), ending in B(h₁). The predecessor h₁ is a nonempty sequence of layers. Use F=U L m, where m is either h₁ or its predecessor. If m has increment q then F z gives z on the emitted word list of L followed by q+r more slots. The second of these is a marker. For m=U z′ it is z′. At B after a previous layer the same position survives by the innermost L in ρ and the nonempty trigger list. Thus Z is the prefix before the last A in m.

IIa. At r≥3 put [width(B(h₁))−1] (U L) after the result, selecting the last slot h₁. There is no special startup position here or in case I.

IIb. At r=2 with h₁ ending B of width n>2, put [Jn+D−1] (U L) after the result. Q=F with m=h₁ by the final D and trigger-free action of h₁. Now h₁ ρ_F(h₁) F F gives E₀ on W₀+2n+1 slots ending F,F. At j=a+1−n install E_j=[W₀+n−j−2]K. E₀ selects it and the remaining K F F gives F.

III. At r=2 with h₁=U m, m is nonempty because two copies of v were used. Put [C−1] (U L), giving Q=F. Now n=2 and h₁ ρ_F(h₁) F F gives E₀ on W₀+5 slots ending F. The selected slot j equals i. Put E_i=[W₀−i+1]K, E₃=[N−5]U. This leaves K F in the startup. Put K to recover F. During a U p reset that same E_i reaches the fourth position of the final emitted list and erases its successor. E₃ there gets N−5+2 operands ending F,F and restores G.

Set ℓ=W₀+u. Choose g of width h′ with its slot a set to [h′−a−2+ℓ−1]p. Then G g gives E₀ on the g list followed by the tail of E, and selects p at Z after erasures. If α is empty use p=K to reach Y with e=H−ℓ−2+t slots. Otherwise p=U f(selector) with the selector of α ending [r−1]K. Then e=H−ℓ−1+r+δ(α)−2+t. Start the stages with g followed by b copies of K, giving Y=[bd]ρ_g(x). There are r−1 copies of g left after the exit. Supply bd+1−r−e extra operands to reach x on Jh′+D slots. Increasing b gives unbounded gain independently of all widths. Use SingleWordDepth.deepen on one strict gain. This proof only needs applied actions and explicitly stored operators under application.

## No leading copy and exactly one trailing copy

Work on the remaining mixed words after C074. The question is whether
the last extra C067 rejection is the only change in the three tests.
Keep the all-L case separate, including the failed length one. Use the
actual row U a b x → b ρₐ(x) a. Read each word from x outwards.

1. Take a score d=J−D>0 with all prefixes nonnegative, no terminal DD
   and a false short-block test at parameters 0,0. Write the word as u
   followed by groups L (LD)*. Here u is empty or ends DDD. Prove by
   simultaneous induction on earlier prefixes h that h and h U take
   a strong first operand and any second to the marker with at least
   two arguments. Apply this to the two calls at a triple D. Read back
   a fixed t such that the prefix u at U adds t arguments to x, allowing
   their values to depend on x.
2. Show that a group on two inputs sends the first to a list ending
   in the child below that group. L gives two slots. At each LD the
   length q+1 becomes λ+1+(J+1)q+D where λ is one at a final L and
   two at a final D. Use a padded receiver to select that final slot.
   Strip one group at a time. The number of groups is at most d.
3. At d>1 the K gain is already strict. Seek two shifts differing by
   two via the final slot, then all lengths by the odd downward step
   when d is even. At odd d, use the same two actions modulo d to
   cancel arbitrary positive cuts. Two U applications followed by K,
   a selector and a trigger can exploit two adjacent slots at the
   first LL to break parity. Check the final LD case separately for
   the exact delay needed. If a second slot in a group is essential,
   locate the two child slots at that same first LL. Seek an open
   test construction using just these actions and deep projections.
4. At d=1 there is one group and K stages give all padding directly.
   Program two fixed appenders and the two states in the reviewed
   one-copy construction. Check all six reset actions, especially LLD
   where the selector lands on the very first slot. Compile arbitrary
   stage lists by absorbing their reversed controls after a parity
   adjustment. Test exchange and composition with zero surplus.
5. Validate exact inputs and bound exceptions independently of proof
   search. Use literal K,U reductions for both endings, independent
   readback, axiom inventory and pinned clean replay. If a route fails,
   keep the strongest proved residual condition and the failed step.
   No implication from finite controls to an unbounded exclusion.

Refinement before implementation. To correct every positive cut for
both parities, vary the final receiver between K, U K and the seed
U (U K) (U K). On the child and one arbitrary input these give the
child on 0, 2 and P+3 slots where P=J+D. A pair of stages therefore
gives net gains δ, δ+2, δ+P+3 on every nonempty stack. Allow δ=0.
Since P and d have the same parity, these suffice modulo d. Select
the last child repeatedly to compile applications. The two adjacent
positions in the first LL now yield consecutive increases in appender
length by using the same number of stages. Thus the common residual
test is again a single projection. At d=1 use the reset construction
just to supply a strict gain, with direct compilation an independent
ordinary control.

For an explicit common correction, bundle D+1 of the second choices
with one first, or D+1 of the first with one third and an initial K.
The gains differ by exactly one since P−d=2D. The two lists can have
different lengths here. Later, to shift appender length, use identical
lengths at the two adjacent positions, fixing every cut before choosing
the payload there.

Implementation details at one trailing copy. Use three triggers after
the adjacent pair selector, so even a terminal LL would leave a positive
increment at either slot. The proof of the projection criterion does
not require the first such pair. Any LL suffices.

At excess one the last argument of the unique group is the value of
the stripped prefix. Use K stages to clear that prefix and use a fixed
list ending in two suitable arguments to address the group. The
restricted controls will be K, U and H(v)=U F (U v), for one fixed
appender F. A second fixed appender L stores the receiver program.
Generate both prefixes by ordinary single-slot appends and a terminal
width-one appender, fixing the width before the entries. Put
B(v)=U K (U v), B=B([a−2]K), V=B(B), R=U V U. For a payload X form
Y=U L (U X). The two states are U Y and U Y applied to the last letter
of the expansion of V. Program L so any two successive letters cancel
on U Y. An odd word length makes R alternate. Arrange the two programs
so U Z V on each restricted control gives R Z. A separate final control
reads X from the long state. Choose a sufficiently long run of padding
K's with the required parity to leave arbitrarily many of them after
that exit. Prove a strict gain with an arbitrary surplus argument list.

## Reusing the five-argument term at any positive height

Target the unresolved U a b x → b (a x) ((x x) x) first, then
arbitrary R in place of ((x x) x). Let W(a,b)=U a b. Keep the
five-argument T(y) and the weight w of C053. Its strongest usable
hypothesis is a conversion R[T(y)] = [h]T(y) for every y and one
fixed h≥1. Test such certificates on symbolic K,T trees by letting
T z give z A and four fresh unconstrained entries. Use the same
proof for every nonempty equal-weight chain, hence all R=S x with
nonleaf S. Check S=x against C049.

Under the hypothesis G=W(K,K K) gives G T(y)=[h+1]T(y).
Insert h−1 copies of W(K,·) around the old initial builder. It
now stores [h−1]x. If P stores [j]x, surround W(P,G) with h
copies of W(K,·). The h+1 extra operands exactly discharge the
new padding, so the new operator stores [j+h]x. Repeat until j is
large. The existing fourth-position decoder costs two and leaves
[j−2]x. Expose the real binder. Apply the parity decision C052.
Compare direct K,U reductions against the symbolic test, including
distinct filler names and a surplus. Inspect the separate 63-leaf
composition witness for ((x x) x) as a cross-check on the 59-leaf
depth-two witness. Neither test is a negative decision for general R.

For an executable positive test evaluate R bottom up using abstract
values K, the stored term t, a value [1]v and unknown. K supplied v
becomes [1]v, and [1]v discards any input. For t z use z A ⋆ ⋆ ⋆ ⋆
with A=[w]K and ⋆ representing any value. Only t t needs a second
expansion, to A A and eight stars. Erasing arbitrary entries from t
itself must give unknown. A final [h]t with h≥1 gives the hypothesis
of the preceding proof. Try weights below the weight of R. Prove
soundness for every positive result by instantiating ⋆ separately at
each step. Compare against literal symbolic head reduction. Failure
of the test does not imply incompleteness.

Try to remove the extra parity test in the executable positive branch.
For a subtree with uniform leaf parity e, track the returned value at
that parity. K can occur only at the parity of w and t only at even
parity. [1]t needs even w and odd parity. [2]t is therefore impossible,
since K on [1]t would require both parities of w. Propagate the stronger
invariant through every value constructor. Also check the weight cutoff
by proving any larger w gives just a K tower on a nonleaf tree.

## Decision by a path inequality for inner blocks

Set U a b z → b (a Q₁[z] … Qₙ[z] z) z. At a leaf of Qᵢ let δ
be the number of right edges minus the number of left edges inside
the block. If every such δ≤n−i+1 then apply SinglePath.weight.
Seek a converse for simultaneous lists of square chains, then
arbitrary trees. A positive case at any one position may leave all
other positions arbitrary.

Write W(f,g)=U ([n]f) g, so W(f,g) z=g (f z) z. Set T(y)=W(C,U y)
where C z v gives z on k further operands followed by v. This
weakened form of the initial plan matters for a square chain. Do not
cancel the test argument v. Then T(y) z gives z on those k operands
followed by y Q₁[z] … Qₙ[z] z and z. If Qᵢ
returns [H]T(y) at T(y) uniformly, H≥n−i+2, an operator selecting
that slot gives [d]T(y) where d=H−(n−i). Use the C076 initialization
and reuse with this operator. Each repeat increases the stored depth
by d−1. A decoder selects the marker in position k+1 and loses n+2
operands. Thus projections can be arbitrarily deep. Apply C056
with its independent parity check. The last bare z has the SAME
parity as its binder, so one cannot omit that check in general.

For a square chain use k=1, slot [5]K. The same construction works
with nonleaf factors of equal weight calculated with base two.
The first two factors guarantee mixed parity. For rank, assign 0 to a
leaf. At an application decrease a positive left rank by one, otherwise
add one to the right rank. Program a long prefix so that T(y) on
[q]T(y) returns [q+1]T(y) for every q needed by the tree. The final
slot is exactly the input. This should compute the rank by substitution.
Uniform leaf parity implies rank zero or one. Compare against literal
K,U steps, including the first passing and last failing chain lengths
at different positions. Separate finite comparisons from kernel proof.
Neither mechanism is assumed necessary on arbitrary trees.

## Selected origins for arbitrary U and repeated inner subtrees

The next target is a uniform exclusion argument with no fixed
multiplicity, including new families that change the application
tree of each repeated block. Generalize C049 by separating selection
within an arbitrary right-hand side from the three rules for passing
through a partial U. The first test is the inner list of C077, especially Q=(z z) (z z)
which passes the δ and parity tests.

Use the grouped steps and exact closed β consequence already checked.
A Pass p t E R n stops just before inspecting the selected copy of t,
after n whole calls from p t with stack E, leaving stack R. Walk
through the rule tree to one specified slot. At a left edge push the
other child. At a right edge pass through the left child. A Pass with
operator K erases one operand. For U, U a, U a b select the first,
second or third slot respectively, charging two, one or zero operands
to saturate U. Steps internal to p are allowed. Active means that
the final head X originates inside the displayed term. Use splits
and reverse head steps to transfer ordinary paths to these derivations.
Index Active by the final height, including height zero. Do not assume a marked operator or stack is
X-free until the final extraction.

Seek a simultaneous induction for nonempty inner lists. For each
pass through p on t with stacks E,R, prove gain |E|−|R|≤1. At equality
prove that p t reduces by grouped head steps to some K s, and to K t
if t also reduces to a K with one operand. No such K-headed term can
pass its first argument. Try bounding each path to a leaf in Qᵢ by
n−i for i<n. Charge −1 for a left step and +1 for a right step, except
when that node was itself the left sibling at some earlier right step.
Charge zero then. Indeed that sibling passed its argument, precluding
a maximal pass at this node. In Qₙ allow one unit on paths starting
right with at least one right step through a literal z on the left.
At equality such a first step gives Qₙ[t] →* K s. The left z rules
out t →* K w. Test closure back through the two enclosing passes
and the two final bare z cases. Exclude by the free head with no
residual arguments on two inert fillers.

Prove the condition executable on arbitrary lists and verify all
nonempty lists of iterated perfect squares, with unbounded height,
as a strict improvement on the δ bound. Compare an independent
path enumerator with the Lean checker and C077 at matching small
inputs. The goal is a sound exclusion. Failure remains open.

### Strengthening before implementation

At an earlier Qᵢ try the larger allowance n−i+1 as well. For a
positive allowance j, prove gain ≤j and at equality a K at the head
at each of the first j levels. Supplying an arbitrary operand reduces
the guarantee by one level. At level one add the preceding implication
when t is K-headed. This propagates through a left edge by cancellation
and through a maximal right edge because a K-headed child is returned
literally under K. At a marked right edge, use the bound zero for the
pass and require strictly less than j for the rest. At the last
unit on an unmarked right edge use the literal z test above. Thus
a positive guarantee need not start with a right step. At earlier
stages in a feed of blocks, the required allowance is the number
of blocks remaining plus two. Step it down one place at a time.

### Generalize to the full ternary tree

The only properties used outside a selected block concern the
charge for saturating U. Test the whole body with separate allowances
−2, −1 and 1 on the three slots. On the first two the combined gains
will be ≤0. On the third require a tower of height one at equality.
This removes the shape and multiplicity restrictions. Pass through a
literal third slot anywhere on a path can rule out a K-headed t.
An edge ending at the literal selected slot needs no such condition.

Use two queries. A loose bound at integer j optionally rules out a
K-headed selected term at equality. A tight bound at positive j
guarantees the tower. A marked node with loose allowance j≥0 can
ask for a tight bound of j+2 on the left when no extra condition is
needed. Equality after stepping left would give a tower of height j+1
at the marked node, contradicting its earlier use. Similarly at a
marked node asking for a loose zero with the additional condition,
a tight bound of one on the left suffices. Equality on the left then
gives →* K t when t is K-headed, so the whole node would be K-headed.
Use structural equality and well-founded recursion on proper subtrees.
Test the pass principle independently of the boolean checker.

### Unbounded lists in all three positions

Apply the whole-tree test to A P (B Q z) R z where P,Q,R denote
lists of operands, A,B are a,b in either order, and either A=a or
Q,R together are nonempty. Check the first two slots by offsets,
independent of P,Q,R. For the third pass a tight budget ≥2 back
through each list. A power obtained by repeated squaring satisfies
every positive tight allowance. The key subsidiary estimate for a
marked nonleaf square is loose zero with a K-headed input ruled out
at equality. It propagates to the right until the left sibling is
a literal z. Aim to allow an adequate tight budget separately at
each list position, then specialize to all lists of perfect trees.
Use C077 for the empty inner list when no other blocks occur.

### Exact threshold with unbounded perfect factors

Contract any nonleaf perfect square tree to a single unit in the
δ recursion. Prove the resulting value ρ still necessary in the
C077 threshold test. At a fork one unit less on the right and
one more on the left suffice. With only one unit left in total a
right child of ρ zero must be the literal z. Use the positive half
of C077 for a chain with any fixed perfect factor, including a
single leaf as factor. This should decide all mixtures of isolated
perfect trees and such chains by counting only the chain lengths.
Compare the resulting formula with independent path tests. Check
the empty list separately and retain the whole-body test even when
the estimate ρ is too large.

## Activation and the last nonleaf block

Try a second whole-body test that charges zero for a right step at
literal self-application as well as at a marked node. This extra saving
is conditional. The hypothesis from C078 alone does not justify it.
Retain on each pass a continuation in which the final exposed X comes
from the selected operand. For comparing p with t ask whether every
such activation of p on some stack gives an activation of t on some
possibly different stack, no later or strictly earlier. Read these
implications as comparisons of least activation times, infinity when
dead. Prove the step inversion for C078's selected origins.

Induct on pass length for gain ≤1 and at equality a one-level K
residue together with either dead p or a strict delay of p t against
t t. Thus the self pass on a live input t cannot gain one. Require
the same whole-body budgets as C078 with the revised charges. At
the first right step exhausting the last unit of a tight query,
require the right child to be built entirely from pairs z z and
require a literal z to have been passed on ties. Its time is then
at least that of t t. Before this point require full charge for
right steps on ties. Left steps respect the comparison because
a K-headed term must erase its next operand. Right steps respect
it by maximality. Restore the U step to make the comparison strict.

Test the theorem on simultaneous lists as in C078, now with at least
one trailing block before a final nonleaf perfect tree. Compare the
clock checker with explicitly enumerated leaf paths. Test failure
when that extra trailing block is absent. For the narrower rule
b (a z) F_h[z] adapt C049 itself, retaining its separate zero-gain
and composition invariants. Each self pass within F_h contributes
at most zero, and the rightmost path gains strictly less than zero
on a layered input. Other cases may remain open.

### Testing the sharp boundary at one final block

Try to refute the unqualified self-application saving with positive
programs for b z (a z) (z z), a z (b z) (z z), and b (a z z) (z z).
In each rule realize W(f,g) x → g (f x) (x x). Set G=W(K,K K).
For a list of closed stages write v for H applied to their successive
outputs starting from F. Seek v v → K v and L v (F F) X X → F.
Starting with H, prefix each stage f in reverse construction order
by W(f,W(previous,G)). If the previous program on f x gives v, this
program on x gives G v ((f x)(f x)) (x x) → v v (x x) → v. Finish
by W(program,L) and use the C045 raw projection criterion. Check
the short subcomputations by a verified stack evaluator and literal
long reductions with arbitrary surplus controls. Bound only the
certificate checks. No failure of the evaluator implies a negative.
Apply C041, C076 and the clock exclusion to reduce the four-copy
case to these programs and the last unresolved right triple.

## A lone perfect tree

Prove the net bound uniformly for b (a z) F_h[z] at every positive
height. The first slot may now achieve gain one, so the K residue
in C079 cannot be assumed. Carry the richer C049 alternative through
SingleFollow. Invert each U pass as before using a separate walk in
the last tree. The previous dead-operator certificate and composition
are uniform in the terminal tree. For F_h compare its activation time
with that of z z. Bound a walk inside F_h by induction, retaining
its continuation. At each left edge lose one. At each right edge use
the active self-pass bound on the equal children. On the all-right
path at the last pair obtain a strict loss on layered input. This
should close the strict and basic arguments simultaneously with the
certificate composition. Test a singleton and at least two further
heights on literal finite pass witnesses. Use C077 at height zero.

For adjacent positions with extra slots investigate the odd-height
positive constructions as a contrast. Try a common return law over
arbitrary trees applied to stages satisfying s s → K s or t t → K.
The transfer must instantiate every occurrence in the actual rule.
Use the three C080 witnesses as controls. Check the height-dependent
padding separately for the inner extra slot.

### The two return equations

For a final tree R and each fixed rule c, test all t against

    t t =β K t   implies   R[t] =β K t,
    t t =β K     implies   R[t] =β K.

The first alone should suffice for b z (a z) R[z]. Both should
suffice for a z (b z) R[z] and b (a z z) R[z]. In each case fire
W(f,g) z to g (f z) R[z] and carry the staged state s satisfying
s s =β K s. Use the same prefix checks as C080 with R treated as
an opaque application, except where the first two returns are needed.
In the second and third rules reduce the initial H t to an equivalent
s using R[t]=K. For the third rule prove the three-slot prefix equation
using R[[d]v] =β v where d is the left spine length of R. This was the
failure when reusing the first program unmodified at height three.

Prove both returns for all odd perfect trees by induction. Additionally
derive a finite evaluation giving sufficient tests for arbitrary R.
Try discharging both returns by adapting the positive terminal-block
machinery. Test where the new positive and negative checks disagree
or leave inputs unknown. A return equation is never assumed necessary.

## Block of the form A[z] (z z) twice at the end

For every block A let T[z]=A[z] (z z). Try the following stronger
clock assertion. In every selected pass of nonnegative gain through
p on t, with continuing activation into t, p is dead or μ(p t)>μ(T[t]).
In either case μ(p t)≥μ(t). Also require gain at most one. At gain
one retain the extra condition that when A is a leaf either p is
dead or t cannot expose K w. Require p t to expose K w at gain one.

Score ordinary paths as in C079 with the equality discount but without
the earlier-sibling discount. Require the paths to the first two
inputs to have scores at most −2, so bare U can break even and U a
must lose. Require paths in A to have scores at most one. Inside
T the left case and the middle case each give gain at most zero.
In the rightmost case suppose both component gains are nonnegative.
Then μ(T[t])≥μ(t t)>μ(T[t]) using the live transmitting t, impossible.
Thus one component loses at least one, cancelling any gain in the other.
If A is a leaf and t exposes K w, only the strictly losing left route
survives. Test the timing assertion on a body D T T with arbitrary D
scoring at most one after marking T as zero. At the final two blocks
any nonnegative gain must take a nonnegative passage through the
receiver. Hence it inherits the clock comparison, strict on restoring
the U step. For D=b(a z) also try A a leaf. A gain of two on D needs
both a and b maximal. Either a is live, transmitting the comparison,
or a t is K-headed, forcing b dead too. The prefix case has net gain
zero at most. Give an unbounded instantiation with arbitrarily many
right triples. Check small literal passes independently and show
how the new check interacts with C079.

Correction before implementation. The comparison is against T[t],
not t t, and by itself supplies no self discount. Use the earlier
sibling discount from C078 only. At a previous right turn through
the very same node, a maximal receiving pass would leave the
forbidden K head. No unconditional self-passage estimate is used.

## Leading squares with a nonleaf first square

Target U a b z → b P₁[z] … Pₘ[z] (a z) z, m positive. Begin with
perfect Pᵢ, first height positive. Extend to ρ(Pᵢ)≤m−i+1 where
ρ is C078's height with every nonleaf perfect tree charged one,
if P₁ starts with z z on its left spine. The first square hypothesis
is essential to the present method. The raw gain assertion for
arbitrary active continuations can fail when P₁ is z.

Avoid the informal transparent constants in the proposed proof by
running two terms in parallel. Let Stop(W,q) say q head-reduces
to W on some stack. Use Sim(W,p,q) allowing replacement of any
subterm of p by such a stopped q, preserving constructors otherwise.
Any head step of p is matched by the same step to a related result
unless q has already stopped. A stopped head stays stopped after
application to any argument.

Prove by simultaneous induction on pass cost and the sum for composition
that gain is ≤1 on a continuing activation and that a maximal pass
through p on t carries, for EVERY W,p′,t′ simulating p,t, the following.
First, p′ t′ stops or both p t and p′ t′ reduce on the empty stack
to the same shape, K t, U t, or U d t with their own last input.
Second, a paired certificate is provided as in C081 with simultaneous
head steps and the matching constructors on both sides. Allow an
escape when the second term stops, still retaining the activation
transfer on the original. In the U case remember Sim t t′. In the
pair case require Sim on both children and a paired certificate on
the first. Record the unmodified pass witnesses on the original side
only. The activations and gain accounting always concern this first
side. Compose when the first certificate consumes an argument t,
the second consumes its output and itself has the stated shape.
The transformed first argument is t′. Peeling U yields U d t directly.
The pair clause uses the gain-one induction at the intermediate call,
as in C081. Keep the two cost inequalities strict by removing one
constructor or one counted head step. At the last literal z recurse
directly through the receiver. In the inner route use composition.

To prove the gain bound one inside each perfect tree, cancel each
gain-one right edge against the next edge up. The latter must strictly
lose. For a gain-one right edge v=q q and parent W=v v, the first
invocation of the shorter pass result with identity simulations and
a stopped head equal to a different inert name gives the literal
shape of v. The K t case forbids a pass and U t loses in the second
slot. For U d t, firing W exposes q P₁[v] with a nonempty suffix.
Simulate q q again replacing only the second q by P₁[v], which
starts with W. Either q P₁[v] stops at W or it reaches U d′ P₁[v]
by determinism of the original endpoints. In the latter case one
more step again reaches W on some stack. Hence any live W activates
itself sooner, impossible. This uses no unproved stability of the
unselected copies. Lift the perfect bound to ρ by ordinary path
induction and check that the two retained operands make the earlier
branches strict. Conclude by the exact closed projection. Check
small literal controls and record the failure at a first leaf.

## Necessary form of a first positive passage in z (z z)

Focus on the remaining four-copy case under closed β. Work with
Q=t t, R[t]=t Q. Search over all actual origin passes continuing to
bare X, including open terms and arbitrary suffixes. Inside R[t]
define an event from stack E to D by a walk to one selected t,
followed by activation of t from D. The target is a positive event
with |E|>|D|. If none exists then no pass can gain two. Prove this
inductively, then take a least positive event over all terms, stacks
and costs. For a pass strictly shorter than this event, prove gain
at most one and μ(p t)≥μ(t) whenever it has nonnegative gain.
If such a pass goes through the outer block, strengthen this to
μ(p t)>μ(R[t]). Continuing subpasses keep the actual activation.

Only the rightmost t can now succeed. The two intervening passes
through t have nonnegative gains, one of them maximal. Their terms
C=t Q, Q=t t and t are all live. The inequality μ(C)≥μ(Q) forces
the nonnegative pass through t on t to keep selecting the inner
route through a and b at every partial U a b on its left spine.
Strip head steps. A nonnegative choice through a satisfies
μ(a t)≤μ(b (a t))<μ(R[t]); otherwise restoring the U would give
the reverse inequality. Each b transmits a t, also at nonnegative
gain. This reaches bare K or U, ruling out a terminal partial
primitive, inactive name or permanently looping head. Record
stack data and gains along this chain. The sum of defects from
gain one is at most one. Try to strengthen to gain zero and test
against the live returns and saturation counterexamples. This is
a necessary condition only unless a global contradiction or a
closed projection is verified separately.

Implementation improvement. Avoid a least-index choice principle.
For each pass return either an explicit positive event with the
required spine (strictly shorter) or the numerical bound and the
disjunction at nonnegative gain, strict delay against R[t] or the
recorded spine. This is local to the selected derivation and does
not assert that all smaller unrelated passes are good. At a first
positive rightmost branch the strict alternative for the passage
through t on itself contradicts the comparison from the other
pass, leaving the desired spine. Apply it directly to the closed
witness. Try to extract a live intermediate receiver. No excluded
middle on unbounded searches is needed.

### Strengthening the first-block test after review

Identity simulation in the implemented argument uses W=v v too.
A stopped v would activate an indefinitely expanding sequence, by
the same full-stack argument. A reviewer observed that v C stops
at W whenever C does. Every tree on C then stops at W by descent
on its left child. By induction every nonleaf tree on v stops at W,
since at a fork with a leaf on the left one either gets W itself
or invokes v C on the nonleaf right child. So replace the left-spine
restriction by nonleaf alone and rerun the first-block comparison.
The right-triple induction supplies a conditional spine under the
time comparison and liveness. It requires no global minimum.

## A closed program when the first leading block is a leaf

Test U a b z → b z F_h[z] (a z) z with h≥7. The active controls
used to break the first-leaf extension of the bound can themselves
be supplied as stages. Use W(f,g)=U f (K (K g)) so W(f,g) z acts
as g (f z) z and H=W(K,U). Take t=3 for odd h and t=4 for even h.
Set b=t+3. Construct two pure terms L and Lr, write r=W(Lr,U x),
y=[t]r (brackets count K layers), q=W(L,U y), v₀=q, vᵢ₊₁=H vᵢ.
Make q q return H q, q vᵢ return [3i−1]H for 0<i<b and
[3b−1]K at b. Arrange q cᵢ → [3i−2]K for cᵢ=[i]r up to t,
then U y, K(U y), K(K(U y)). Arrange q r → [t−1]r.

Program these responses by extending A(v)=U(K v)K with three-
and four-slot appenders. Dispatch on the head of each input with
K selectors. Count indices from zero and check disjoint gaps, in
particular the fourth control needed for even heights. Obtain
vᵢ vᵢ → vᵢ₊₁ below b, K v_b at b, so F_h[q] → K v_b.
Successive controls recover vᵢ₋₁. Thus stages K repeated t times,
U,K,K,U L ending in U K (K K) yield a term G with G r → [t−1]r.
Group the nine stages K five times,U,K,K,U Lr into groups erased
by G to obtain P F → r for x=[5]F. Arrange r ([25]K) → [4]F.
W(P,A([25]K)) F X X then converts to F. Use the actual probe
convention, closing the projection at the required variable.
Check independently on raw terms for both parities. No sharp
threshold or conclusion for other block orders is assumed.

## A programmable test on an arbitrary second leading block

Use t=3. Only the finite control list and final decoder are fixed.
Let a command at i in 0..6 send q vᵢ to [m]H or [m]K, or to H vᵢ
or K vᵢ. Ordinary entries use val at j=s−3i, retaining commands
use [s−j+4] of H or K so that the last vᵢ is applied. The same
spacing proof applies. Allow independent commands at all seven
positions. A supplied table suffices if bottom-up evaluation of
R at q can certify K v₆. The earlier descent and closure now
apply without any requirement on the values vᵢ vᵢ.

Use tags for unknown, vᵢ, K vᵢ and [m]H or [m]K. Apply one K
layer by deletion, H on vᵢ by increment, K on vᵢ by guarding.
For vᵢ vⱼ inspect the command for j and the 3i operands after
q vⱼ. A fully padded result loses 3i layers. One fewer exposes
the last vⱼ and two fewer with final K selects vᵢ₋₁. At i=0
read the command directly. Unproved cases go to unknown.
Prove soundness for every successful evaluation.

Only R[J] is inspected in the three-control version. For a
nonleaf z B₁ … Bₗ put e=l−1 if B₁=z, else e=l−1+11+e(B₁).
Then J J followed by e erasures determines R[J]. Use h=e+1
as size parameter. Require the gap e+2 to be 3, 4 or ≥6.
Compare literal programs with accepted labels, including a
small nonperfect example and a family outside the first grammar.
No converse is proposed.

## Eliminate the search over arbitrary command paddings

For N leaves, the index of any value or guard is at most the
leaf count of its subtree. Cap each give command at 4N. Show by
induction that the old and new evaluations are equal or are both
padded with at least N+1 minus the current leaf count layers.
In the latter case a higher fork can see at most one deletion
on the way back up, or ignore the argument or apply bare K to it.
A new discrepancy in a state product uses at most 3N layers.
Consequently the final guarded-six test is unchanged. Enumerate
the seven finite choices by nested short-circuit search. This
decides existence of a passing table, without claiming that
failure precludes another program. Use the supplied-code
direction for concrete witnesses without enumerating every table.

Strengthen the size check. Count a guarded state i at index i+1.
The real bound on the index is the older maximum right-minus-left
path delta. It follows by checking each action, including a
preceding-state step on the left. Therefore delta < 7 can be
discarded before this particular search. Equality at eight leaves
requires the right comb. Test it by an explicit table and test an
arbitrarily extended family with ignored subtrees. Contrast this
certificate bound with the actual exclusion threshold.

Repair the missing gap five. When h=4, the positions 53 and
58 cannot be reached successively by steps three and four.
Reach 51 from 42 using three threes with K, then replace C by
W(C,A(v)). On x this appends v,C x,x to the arguments supplied
by C x, so v is at 53 and the next extension starts at 54.
A four reaches 58. Keep all later positions unchanged. Recheck
the previous weight-four control with this new appender. The
only remaining small weights are zero and one, both excluded
from guard-six success by the path bound alone.

Check the limit of the finite search on perfect blocks. When
both children have the same tag, a state can rise by one, fall
by one, become guarded at the same index or be lost. A guard
loses one on the next squaring. A padded or unknown tag can
never become a state or guard through further squarings. Thus
any surviving state index, counting its guard, must have the
parity of the perfect height. Guard six is impossible at even
height, yet C086 proves all even heights at least eight positive.
At odd heights at least seven exhibit the commands implementing
the earlier transition and prove alternation. Check two families
with arbitrary ignored arguments and the small examples directly.

Test whether all accepting tables could instead have a constant
padding bound. Put P = the six-edge right comb and Z=(z z)(z z).
For n≥2 consider Tₙ = (z z) P Z … Z P with n copies of Z.
A final guard six forces the last P to be state six, hence the
first six commands all use H on their argument. Consequently
Z is unknown. Two successive unknowns erase any chance of success
unless (z z) P is padded. To give the last K at just the right
point it must be [n]K, forcing command six to give [n+3]K. Prove
the converse for arbitrary Z₁,…,Zₙ. Hence a linear bound in the
number of leaves is order-optimal for this test alone.

Combine the new positive search and both C086 parities with
C084 and the ordinary path test on b P[z] R[z] (a z) z. Return
a three-way answer. Prove every definite answer correct and
evaluate the algorithm symbolically on P=F_i and R=F_h. It should
return false if i>0 or h≤2, true at i=0 and h≥7, and report no
decision at just (0,3), (0,4), (0,5), (0,6). This last report
only describes the algorithm, so further evidence at a gap
should be recorded independently.

## Shorten both state sequences to four

Try the double construction at height five. The outer program
must send q to p q instead of returning a fixed eraser. Use four
states on controls six down to three and answer control two by
K p so it skips control one. On the inside, use a five-layer marker,
four stages, then three stages and the first program. Both lists
use control five. Make it act normally at state one. At state four
the first of three remaining triples begins with F₅[[5]r]=βr,
so a response [6]K on r should select state three. The two remaining
controls one and zero leave [3]r after returning the marker.
Group the nine decoder stages as 3+2+2+2. Check the recomputed
indices, purity, all dispatch responses, literal projection and
every row by a separate head stack. This is ordinary verification
outside the combined Lean replay.

## Finite tables on inner trees

For b (a Q₁ … Qₙ z) z, improve the positive test by allowing a pure
finite set of intermediate results as well as every padded marker.
Use a name for each new pair not marked for a return. When an
unpadded operator meets a marker at depth j choose either a return
at depth j+1 or a new name. A padded operator must lose a layer.
Equal pairs share a choice. Look for depth at least two plus the
number of later blocks, with the independent whole-body parity test.

Construct each named program as an appender, choosing distinct
widths. The first selector can detect a pure input by its width.
On a marker at depth j the selector at position j decides the
return. For pure inputs to a returning row the desired slots are
near the end. Use extensions of length four and two to program
exactly those positions, keeping the decoder at the end of the
marker. Depend only on later names. Check all slots, repeated
symbols, β purity, ordering, and explicit program traces. Compare
the test with the existing bounded tree corpus, including the
empty list, without interpreting any unknown negatively. Test if
independent perfect factors of unequal heights can be covered by
a single formula. Any new results here are ordinary arguments.

## Two different lists at height four

At height four use a separate state chain at q′=U B q with B J assigning a different
offset and B c9 giving [4]K. Let w_i=H^i q'. Program q J→[1]K so q detects
different states. Get W(U B,p) q→w2 since w3 q triggers q(K v3). This
bypasses the dangerous duplicated c9=U y. Use m=8 split 2,2,2,2,1,3 and
program q' c4, q' c2 with an appender T distinguishing w1 from R[c4],R[c2]
to make the safe overlaps compatible. Target three erasures as at h5.
Try the small table entries first then a bounded literal projection.

## Beyond the fixed-marker table

At one inner block Q=(z z) (z (z z)), C091 is stuck at depth zero.
Use a sequence S₀=t, Sᵢ₊₁=W(Sᵢ,Sᵢ) with W(f,g) z → g (f z) z.
Aim for Q[Sᵢ] → [2]Sᵢ₊₁ at every needed i. Establish the table
on S₀ using different prefix lengths to detect each Sᵢ. Check the
mixed trigger independently from the layer count, then explicitly
compose a certificate for a pure depth-two program. Try a smaller
slot allocation by choosing disjoint response positions first and
packing the pairs of tests next. Generalize to arbitrary Q by a
bottom-up test, compare with C091, and explain all remaining gaps.
Treat the proof as ordinary, with computational checks.

## An open pass on the other five-leaf block

Set Q=z ((z z) (z z)) in the one-block rule. Test whether
a stored open t with t t → Y, Y Y → K Y, t (K Y) → [2]Y can
pass on to the rightmost t while removing two operands. Label the
five copies separately, retain the full stack at the last encounter
and verify the projection endpoint by an independent stack replay.
Check Q[Y] separately. An open test cannot by itself certify a closed
basis. Identify which closed input or which invariant is still missing.

## Even perfect heights in the open counterexample

Replace Q=z F₂ by z F_h, h positive even. Keep Y Y=K Y and
use the alternation of successive squares. Retune the trigger
using e_w=w+h−1. Check the selector spacing, the ordinary return
equations including failure of reuse, and several literal head
runs. Only claim exact pass costs for the checked instances.
