# A stack bound for the third copy

Let V a b z = b (a z) (z z). In ordinary head reduction of K,V trees write E for a list of operands and |E| for its length. The next operand comes first. Let X be an inert name. Then

    p X E →* X R     implies     |E| ≤ |R| + 1

whenever p and E are X-free. Equality is attained by K. The result allows active terms in E and any number of occurrences of X in R.

In particular p X F F cannot reach bare X for any X-free p and distinct fresh F. Closed β completeness would give such a path, by taking a representative of λz.K (K z) and applying it to X,F,F. See [SingleVisible.need](../formal/FrontierResearch/SingleVisible.lean). Thus K and V fail. [SingleArity.three](../formal/FrontierResearch/SingleArity.lean) combines this with [the earlier reduction](2026-12-14-single.md). The positives with three copies of x and one each of t,b are precisely

    A x x (B x)      A x (B x x)      A (x x) (B x)

in both orders of t,b. The [census](../results/single-counts.txt) gives six bases and 274 exclusions.

## Which copy supplied the head?

Trace a final head X backwards to its source occurrence. When a contraction duplicates an argument only one copy contains that particular descendant. The others remain real programs that can run before it. [SinglePass](../formal/FrontierResearch/SinglePass.lean) records this information without putting any reduction restriction on unselected copies.

Write Pass(p,t,E,R) for the segment from p t E to the selected occurrence of t as operator with stack R, before inspecting that copy. Write Active(M,E) for a successful path from M E with the final X coming from M. Both relations count whole K,V contractions. An activation in an application comes from its left child with one extra operand, or from its right child after a Pass segment. X itself is active with any stack.

For Pass, a step within p just starts a shorter segment. At K the argument after t is removed. At V the stack must begin y,z. Select t z in y (t z) (z z) and then take its left child. At V a, one operand z is required and the resulting stack starts with a z and z z. K a would erase t. Finally V a b gives

    b (a t) (t t) E.

Either we select a t through b and t through a, or t t through b (a t) and then t on its left or right. These seven clauses are the inductive definition. For every ordinary step M → N, Active(M,E) in n+1 steps is equivalent to Active(N,E) in n steps, and a reducible M cannot activate in zero steps. The Lean proof inverts the three possible positions and all three copies of the final argument. Consequently an ordinary successful trace from p X E gives a marked trace. The X-free hypotheses force its chosen occurrence to come from the displayed X. Replaying its Pass segment and using determinism identifies the actual final stack.

## Comparing activation lengths

A term is live if it has an activation with some stack. This definition excludes success supplied solely by the stack. Write M ≥ N when every activation of M yields one of N with no more steps, possibly on another stack. Use M > N for a strict decrease.

* M and N both ≥ Z imply M N ≥ Z, by inversion of Active.
* A step M → N and N ≥ Z imply M > Z.
* A live term T cannot satisfy T > T, by induction on the length of an activation.

These are implications between finite witnesses. [SingleClock](../formal/FrontierResearch/SingleClock.lean) never has to decide liveness. Write L(M) if M is live and reduces at its head to K u, V u, or V h r with L(h).

## The simultaneous induction

For a segment exposing t in M, call d = |R|+1−|E| its cost. We use integer differences here. The formal proof compares natural numbers directly. A segment is followed by an activation from t with exactly the exposed stack R.

The certificate G(M,t) records a special segment of cost zero. Strip any head steps in M. What remains must be one of these forms.

* K t with one operand removed.
* V t with the segment through y described above, of total cost zero.
* V h b with stack y,E. Select h y through b on stack (y y),E, exposing h y with a stack S of length |E|. Then use a G(h,t) segment starting with y,S.

The certificate includes the actual stacks and step counts. Given the continuing activation of t, a G certificate yields both an activation of M and L(M). See [SingleZero](../formal/FrontierResearch/SingleZero.lean).

Induct on the number of steps in a segment, using the sum for two consecutive certificates. Prove these three assertions together.

1. Pass(p,t,E,R) has d ≥ 0. At d = 0 either p is dead and G(p t,t), or L(t) fails and p t > t t. In either event p t ≥ t, by the application comparison.
2. If L(p), L(t) and d ≤ 1, then p t > t t.
3. Given G(M,Q) starting with y,E followed by G(Q,t), obtain G(M y,t) starting with E, with the same total step count.

On a shorter segment transmitting the right copy in t t, assertion 1 forces cost at least one. Indeed t is live and t t > t t is impossible because this very segment and its continuation activate t t. If L(t), assertion 2 forces cost at least two.

**Proving 1.** Strip a step of p by induction. K has cost zero. V has the same cost as y transmitting t z and the zero case gives the required G certificate. V a has cost two.

For V a b with selection in a t the cost is the sum of the transmission costs through b and a. Both are nonnegative. At equality both vanish. If G(a t,t) is obtained with a dead, then L(a t) forces the first alternative through b too. Both a and b are dead, hence so is V a b. Assertion 3 on b (a t) with next operand t t gives the certificate after the initial contraction. Otherwise L(t) fails and b (a t) ≥ a t > t t. The application comparison followed by the initial step gives V a b t > t t.

For selection in t t let c be the cost of transmitting t t through b (a t). Selecting the left copy gives c+1. Selecting the right gives c−1 plus the shorter self-transmission cost. Thus equality requires c = 0 and self-cost one. This rules out L(t) and gives b (a t) (t t) ≥ t t. Again the initial step makes the comparison strict.

**Proving 2.** K and V are dead, and V a has excessive cost. At V a b we have L(a). In the first branch the cost through a cannot be zero by assertion 1 and L(t). Thus it is one and the cost through b is zero. Use assertion 2 through a and assertion 1 through b to get the strict comparison as before. In the square branch self-cost is at least two, so c = 0 for either selected copy and the same argument works.

**Proving 3.** Head steps and K Q pass to the shorter certificate. V Q gives V Q y directly by the last G clause. At V h b, first combine G(h,Q) with G(Q,t) to get G(h y,t). This yields L(h y). The recorded transmission through b has cost zero, so assertion 1 gives G(b (h y),h y). Compose it with G(h y,t) with next operand y y. This gives the desired certificate after restoring the initial head step. Each use of the induction hypothesis omits at least that first step.

[SingleLoss](../formal/FrontierResearch/SingleLoss.lean) combines the estimates and [SingleArity.bound](../formal/FrontierResearch/SingleArity.lean) applies the first one to X. The [controls](2026-12-14-single-arity.py) test 56,991 small configurations, including 2,226 with equality. The [output](../results/single-arity.txt) is a regression check only. The proof uses no bound on the tree, stack or path. It bounds the **net** change in arity and says nothing about survival of the original operands. It depends on the two identical children in z z. Replacing them by arbitrary unequal subtrees needs a new argument.
