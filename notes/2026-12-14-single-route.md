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
