# A syntactic decision beyond individual simple typing

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Construction](2026-12-14-single-powers.md) · [Lean decision](../formal/FrontierResearch/SinglePowers.lean) · [Tests](2026-12-14-single-direct.py)

Work under [closed untyped β](../research/problem.md) with K and U t b x. Two names occur once each. Let the remaining name have arbitrary multiplicity. In a subterm a P₁ … Pₖ call each Pᵢ a direct operand of a. When the remaining name is an earlier binder a, assume **no direct operand of a is a itself**. For x the weaker assumption of no literal x x suffices.

**Decision.** Accept precisely these two forms, with braces meaning separate operands and powers meaning unary iteration.

* A {x}ᵐ (B {x}ⁿ) with m,n positive, A,B the first two binders in either order.
* b {t}ᵐ (tᴶ x) {t}ʳ with J,r positive, m nonnegative and m+J+r ≥ 3.

Every accepted tree gives a basis. For the first form this is [C040](../research/claims/C040.md). For the second use [C057](../research/claims/C057.md). [SingleSimple.necessary](../formal/FrontierResearch/SingleSimple.lean) proves the negative direction unconditionally under the stated syntax promises. [SinglePowers.decision](../formal/FrontierResearch/SinglePowers.lean) combines both directions, discharging the positive premise. Its corollary `typed` requires the two occurrence counts and a finite simple typing of the primitive.

The restriction holds whenever U is simply typable in isolation. For a finite simple type give each leaf of the type size one and each arrow one plus the sizes of its two parts. The result type of a prefix headed by a is no larger than the type of a. Its next argument has strictly smaller type size, so cannot be a itself. [SingleSimple](../formal/FrontierResearch/SingleSimple.lean) formalizes the usual assignment of a single type to each binder. One base type suffices since distinct atomic types in a successful typing can be identified. The restriction also permits untypable inputs. For instance t x (t b) has no direct t argument at a t head. Writing the type of t as α → β → γ would force β = β → γ. Conversely b (t x) b, a [known basis](2026-12-14-single-loop.md), illustrates why the direct-operand hypothesis cannot simply be dropped when the middle binder repeats.

## The missing two-branch obstruction

Write a for the repeated earlier binder and d for the other earlier binder, in either order. We first exclude

    (aᵏ x) (aˡ (d {a}ⁿ)),   k ≥ 1, l,n ≥ 0.

If n ≥ 1 the occurrence of d lies under an application headed by d. More generally take a right operand built by application from a and subtrees d P, where P is any tree on a,d. This requires every d to be within such a two-child application tree. [SingleShield](../formal/FrontierResearch/SingleShield.lean) generalizes the [stored-argument proof](2026-12-14-single.md) of C042. The witness required for exchange starts as p F X with p closed. F and X are distinct inert heads. The safe terms include K,U,X, each F with at least one argument, and each P F with P closed that cannot expose F after appending any number of X's. They are closed under application. The last kind is called a lock.

At a U contraction a lock on the slot for a is impossible, since the result starts at F. A lock on d is harmless, because its F is protected by an application in the right operand. For a lock on the final slot the two earlier terms are closed. The inability to expose F extends to the inner a F. Otherwise repeated applications of a could still expose F by [selective replacement](../formal/FrontierResearch/SingleHead.lean), and appending the right operand preserves that property. This proves preservation of safety. As in [SingleStore.fails](../formal/FrontierResearch/SingleStore.lean), p F has to be locked since p F X exposes X. The operand of X would be safe yet reach bare F, a contradiction.

When n=l=0 the trailing operand is d and [SinglePower](../formal/FrontierResearch/SinglePower.lean) applies. For n=0, l>0 and k=1 use [SingleDiagonal](../formal/FrontierResearch/SingleDiagonal.lean). The remaining case uses the following stronger invariant.

### A visible operator leaves a positive depth

Let k≥2. Take **any** tree R built by application from a and the pair a d. The body is (aᵏ x) R. Call p visible if p contains no X and p X with some finite list of X-free arguments reaches bare X by whole head contractions. Neither p nor the arguments must be closed. The other name F is allowed throughout. [SingleBuried.visible](../formal/FrontierResearch/SingleBuried.lean) gives a fixed depth e≥1 for which p y =β [e]y on every raw two-name input y. Here [e] means e nested applications of K.

Induct on the length of the successful path. A step in p leaves the same problem on a shorter path. A free head cannot work. K gives depth one, while K with one fixed argument loses X. For U consider which of the three supplied slots contains X. A shortage of arguments would expose an abstraction.

* At a the result is already headed by an applied X, which cannot reach bare X.
* At d all X's in the reduct come from copies of a X within R. Here a and the value z supplied at the last slot are X-free. By [SingleExtract.extract](../formal/FrontierResearch/SingleExtract.lean), a successful path from the reduct gives visibility of a with a path no longer than the remaining path. This is strictly shorter than the starting path. By induction, a acts by a positive depth e. Consequently aᵏ z erases the trailing operand, leaving [ke−1]z. The rest of the stack is X-free. By [the head observation](../formal/FrontierResearch/SingleVisible.lean), a β-equivalent stack would still have to reach bare X, an impossibility.
* At the final slot all X's are in aᵏ X, again in copies of a X. The same extraction yields a positive depth e for a. Now the operator U with its two fixed arguments acts by depth ke−1≥1 on every y. The value of R does not enter this calculation.

This proves the induction independently of the binder order. Completeness would supply a visible operator returning bare X on the empty stack. The positive depth instead exposes a lambda. This excludes the family, including R=aˡ d for positive l.

### Exhaustion of the promised syntax

[SingleDirect](../formal/FrontierResearch/SingleDirect.lean) uses two earlier necessary conditions. With one x, an applied x is protected, ruling out identity by [SingleGuard](../formal/FrontierResearch/SingleGuard.lean). If x lies wholly in the last child the operator of the body contains no x, again ruling out identity by [SingleStack](../formal/FrontierResearch/SingleStack.lean). Thus x is bare and lies in the operator of the root application.

Every subtree on a alone is a, since any fork on a alone would contain a a. An a-headed node therefore has at most two children, each containing d or x. If the head is a it must have two children. The first contains x and the second d. These are exactly the excluded two-branch forms above. If the head is d, all children other than the one containing x must be a. The distinguished child is a unary chain on x, and it cannot be last. A chain of length zero leaves only a flat list of bare operands and fails the composition test [SingleStack.shallow_fails](../formal/FrontierResearch/SingleStack.lean). The order with d first fails the exchange test [SinglePrefix.blocked](../formal/FrontierResearch/SinglePrefix.lean). The remaining order gives precisely the repeated-first powers. The sole negative power is excluded by [C055](../research/claims/C055.md).

[SingleRecognize](../formal/FrontierResearch/SingleRecognize.lean) checks the syntax of the earlier powers and the count cutoff. The combined Boolean test takes linear time by traversing the input a bounded number of times. The last-repeat branch uses [SingleDecision](../formal/FrontierResearch/SingleDecision.lean). Both [Q004](../research/questions/Q004.md) and [Q005](../research/questions/Q005.md) remain **open** without the additional restriction.

## Finite controls

The [census](../results/single-direct.txt) checks the first-repeat recognizer against explicit generation, and independently groups type equalities in a graph before rejecting cycles. Across 31,168 bodies with two through six copies it found 1,052 typable, 1,414 with no direct self argument and 34 accepted. These counts are per fixed choice of the first binder. They do not count all bases outside the promise.

For the visibility invariant the separate control uses all programs on K,U,F of one to four leaves, four choices of repeated stack entry, lengths zero through four and 24 choices of the rule including both orders. The empty stack occurs once per entry choice. The test checks that every observed bare hit has positive depth and there are never two distinct successful depths for a fixed program and rule. Among 226,080 trials, 2,400 were hits and 6,661 reached the 64-step limit. These last trials are **UNKNOWN**.
