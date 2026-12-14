# The exclusions among the 180 bodies with four leaves

Fix K and a rule U t b x whose body has one of the three permutations of counts 2,1,1. Use [closed untyped β-conversion](../research/problem.md), with all closed targets including divergent terms. The [last positive construction](2026-12-14-single-loop.md) settles b (t x) b. Both t x (b x) and b x (t x) also work. The other 177 fail.

[SingleAll.reduce](../formal/FrontierResearch/SingleAll.lean) isolates the last case in Lean. [SingleLoopBasis.four_leaves](../formal/FrontierResearch/SingleLoopBasis.lean) finishes the classification. [C040](../research/claims/C040.md) handles the 60 with two x leaves. For the remaining 120, first eliminate all except three by a syntax test, then use an argument valid at every positive power in two of those three. There is no simple typing assumption.

## The syntax tests

Use the [head path convention](2026-12-14-single.md). A grouped step fires K or U at the head with the necessary operands, leaving the remaining stack untouched. Use X for the fresh name, F for a second inert name. A protected term is an atom other than X, a nonempty application headed by X, or an application of two protected terms. It cannot reach bare X. A loose term is an X-headed term or a spine whose operands are protected or equal to X.

[SingleGuard](../formal/FrontierResearch/SingleGuard.lean) evaluates the body assuming each slot is protected or bare X. It distinguishes protected X-headed applications and can also report a loose result or give no guarantee.

* A protected result on protected, protected, bare inputs rules out identity. In a path from p X with p free of X, the first U step consuming X would give a protected term. K would lose X.
* A guaranteed loose result for all eight assignments makes looseness invariant. This prevents a path representing F (F X). After exposing the first F its operand must be protected or bare. Neither possibility can expose F with an operand reaching X.

[SingleFirstHead](../formal/FrontierResearch/SingleFirstHead.lean) extends the exchange obstruction. With head t the leading operands may each be t-only trees or b-headed trees with arbitrary arguments. The remaining operands must omit b. The proof tracks whether the first argument can reach the older name with further inputs. Both lists can be empty.

[SingleFour](../formal/FrontierResearch/SingleFour.lean) combines these tests with the earlier weight, parity, last-only and power exclusions. It reduces five Boolean checks in the kernel, one for each parenthesization and all labellings. Size and count lemmas show that no tree satisfying the premise escapes the five cases. The residual bodies are t x (t b), b x (b t) and b (t x) b.

## Extracting a stored term

Call an X-free p visible if p X reaches bare X on some additional X-free stack. Its entries may contain K, U and F and may become active.

**Extraction.** Suppose r is built by application from copies of q and X-free trees. If r reaches X in n steps, q reaches X with some X-free stack in at most n steps.

Induct on n. The zero case forces q = X. When the head is outside the copies, one step preserves the construction, including any duplication. Otherwise the term is q with a stack of stored terms. Mark all occurrences of X in the head copy red and the rest blue. Erase red to F in one replay and blue to F in another. Both replays can take every step, as no step inspects a free name. The final occurrence survives in one replay. If red survived, the new stack is X-free, as desired. Otherwise the head copy can be erased and one step taken outside all remaining copies before the induction hypothesis is used. See [SingleExtract.extract](../formal/FrontierResearch/SingleExtract.lean).

## Iterated diagonals

Write a⁰ d = d and aⁿ⁺¹ d = a (aⁿ d). Fix n = j+1 ≥ 1. In both binder orders (a,d) = (t,b) or (b,t), take U t b x = a x (aⁿ d).

[SingleDiagonal.visible](../formal/FrontierResearch/SingleDiagonal.lean) proves the following necessary actions for visible p. The equalities are β-conversions on arbitrary raw arguments.

* In both orders p may act like I or K.
* In the first order the additional possibility is p x (p y) = x y. This includes I.
* In the other order p may act as U, so p x y z = y z (yⁿ x).

Induct on the length of a visibility path. Steps within p give a shorter path. A free head cannot work. K has the required action and K a loses X. Bare U in the first order and U d in the second order put X at the head with extra operands, or stop too early. Bare U in the second order already has a listed action.

In the first order, U a X with next input y gives a y (aⁿ X). Extraction gives a shorter visibility path for a. The K action would lose X. In the cancellation case, including I, put p = U a. Then p x y = y (aʲ x). Thus

    p x (p y) = (p y) (aʲ x) = (aʲ x) (aʲ y) = x y

by j further uses of cancellation.

For a two-argument prefix in either order we get a X (aⁿ d), hence a is visible by a shorter path. The K action gives identity for the prefix. Identity or cancellation at a puts X at the head with an extra operand. In the remaining case a acts like U in the second order. Write L = aʲ d and A = a L. For any y,

    a X A y = A y (Aⁿ X) = y (Aⁿ X) (yⁿ L).

With no extra operand, a path to bare X would imply y (Aⁿ X) (yⁿ L) = X y even at y = F, impossible. Otherwise extraction gives a path from A X with an X-free stack to X. Yet A X z = X z (Xⁿ L) for arbitrary z. A nonempty stack gives too many operands. An empty one would imply X F (Xⁿ L) = X F, also impossible.

Finally [SingleVisible.need](../formal/FrontierResearch/SingleVisible.lean) starts at a closed representative of λx.K (K x). Completeness would give an X-free p with p X y z reaching X for **every** y,z. Set y = z = F to obtain visibility and immediately rule out I, K and the second-order U action. In the cancellation case set y = p F and z = F. This forces X F F = X. Thus neither order works at any positive n. No λ equality was inferred by cancelling free inputs.

## Checks and limits

Run `python3.12 -B notes/2026-12-14-single-four.py`. The [checker](2026-12-14-single-four.py) permutes names, tests actual spines after literal replacements and replays action controls at powers 1 through 12. The [counts](../results/single-four.txt) combine the two earlier-repeat rows with C040 and the positive result C048. The numerical counts are external to the logical Lean theorem. The proof uses no bound on trace length or witness size.

For U t b x = b (t x) b, if t,b and the stack are X-free, a path from b (t X) b on that stack to bare X would force visibility of t by extraction. The last b can be active. The candidate obstruction at this point was that no closed p admits a head path p X →* X. [The positive theorem](../formal/FrontierResearch/SingleLoopBasis.lean) disproves it. The larger [decision question](../research/questions/Q004.md) remains open.
