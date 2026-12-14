# A closed exchange obstruction without a bound on projection depth

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Proof modules](../formal/FrontierResearch/SingleEnding.lean) · [Direct controls](../results/single-return.txt)

Use the [closed untyped β convention](../research/problem.md). Let K be the first projection. Start with the literal words of [C061](2026-12-14-single-word.md) for the rule

    U a b z → b P₁(a) … Pₘ(a) ρₐ(z) a T₂(a) … Tᵣ(a).

Here r ≥ 1. Each P,T is any application tree on a. Start at z and read outwards. The first letter is L, and L(v) = a v, D(v) = v a.

**Theorem.** The pair cannot represent λx y.y x under either condition.

1. There are at least two leading slots and the last letter is D.
2. All leading slots are bare copies of a, possibly none. The word ends in DD followed by any number of blocks D or LD.

This removes the weight bound and, in the first case, the restriction to two initial bare copies. For instance LLLD fails when m ≥ 2 and r = 1, despite having weight 2. The result also permits a larger grammar in the first case, given below.

**Separation.** With bare lists and m ≥ 2 the examples Lʳ⁺²D have closed representatives of λx.[d]x at **every** depth d ≥ 0, including identity. Here [d]x denotes d nested applications of K to x. They admit open exchange, a tree containing a previously available name f and sending x to x f. They cannot realize open composition x ↦ f (g x), nor can they realize the closed exchange target λx y.y x. In particular unlimited projection depth does not suffice for completeness on the full one-repeat promise.

## Extending a fixed prefix

Use the raw deterministic grouped head machine on K,U and inert X,F. An old term or stack contains no X. An old p is visible if p X followed by some old stack reaches head X with any residual operands.

Write p ⇝ z when, for **every** list l of operands, there are lists t,s such that

    p (l ++ t) →* z s.

A list denotes separate arguments and ++ concatenates lists. There is no constraint on any of the three lists here. This is a property of reaching an actual term z with further operands. It implies an observation at head z when z is inert. Say p returns if p z ⇝ z for every z.

The relation ⇝ is transitive. Given a first trace to z s, use s as the prescribed prefix for the second trace. Appending its required extension to the original input preserves every preceding step. Supplying an argument on the left side of ⇝ preserves it. If p y ⇝ z for every y then p ⇝ z, since the empty prefix can be extended by K. [SingleReturn](../formal/FrontierResearch/SingleReturn.lean) proves these facts.

A closed representative of λx y.y x gives one old p with both

    p X K F →* X,                 p X F →* F v

for some v. Indeed substitute in the two applications of the closed β equation, then use bare and unary head exposure. The left test makes p visible. The right test rules out p returning, since no extension of F v can expose X. It also rules out p reducing to U, since U X F is partial. There is no cancellation of applications to a fresh variable and no η step.

## The induction on visibility

The key is to show that every visible p either returns or reduces at the head to U. Count grouped steps to the successful head X, allowing any residual stack. An internal step of p decreases the count. K and U a return. K a loses the marked argument and an old inert head cannot help. Thus take p = U a b. Let c be b applied to the leading list for a. After one step the run is at

    c ρₐ(X) a T₂(a) … Tᵣ(a) l.

By [extraction and freezing](2026-12-14-single-word.md#following-a-name-to-the-head), c X reaches head X on a shorter run, replacing ρₐ(X) by the inert name. The stored expression ρₐ(X) itself has a shorter successful run on some old stack. Extract a X as well, using the innermost L. The two operators c and a thus have the induction alternatives. This argument still works if the successful computation reopened or copied its stored argument.

Put R = ρₐ(z). If c returns, p z ⇝ R. Otherwise c reduces to U. Give U R a another input y, extending the prefix if necessary. The call exposes a with the list supplied for R,y. Its first two operands both have head R. With zero leading slots they are ρ_R(y),R. With one they are P₁(R),ρ_R(y). If a returns it reaches the first of these on some extension. If a reduces to U it selects the second, again allowing more operands. Either way p z ⇝ R. This is [SingleResolve](../formal/FrontierResearch/SingleResolve.lean).

If a returns, every L preserves the relation to z by transitivity, and D preserves it by application on the left. Thus R ⇝ z. If a reduces to U use the following two cases.

* For the second ending condition with zero or one leading slot, the [two-input proof](2026-12-14-single-word.md#two-inputs-when-there-are-fewer-leading-copies) gives z with at least two operands for any two further inputs. This implies R ⇝ z. It uses the same literal word in the rule and in the middle operand.
* For at least two leading slots and a final D, use the successful trace from ρₐ(X). It starts with a head and at least two internal operands, built only from a,X. Follow those three terms, replacing X by arbitrary z. Flattening an application at the head retains two internal operands. At a, replay its fixed reduction to U. It needs a third operand, which must be present in the successful run and can be supplied by extension in the new run. In U A B y, the next head B and the first two operands P₁(A),P₂(A) are independent of y. They again use only a,X in the original calculation. Continue on the shorter run. Arriving at X in the original exposes z in the replay, so R ⇝ z. This argument uses success and makes no termination assumption. The recursion in [SingleShelter](../formal/FrontierResearch/SingleShelter.lean) uses the number of head steps and, during flattening, the structure of the current head.

In either case p returns. This completes the induction and proves the theorem.

## Different coefficients along the same path

In case 1, start at z. The following two operations may be used in any order, with at least one section.

* Append any a-only tree as a right operand.
* Take a section with coefficient H(a), any nonempty a-only tree. Apply H(a) on the left. Repeat left application of H(a) or right application to any tree of copies of H(a) in any order, zero or more times. Finish by appending a tree of copies of H(a) on the right.

The first trailing operand can now be **any coefficient used by a section**. Subsequent trailing operands are still arbitrary a-only trees. The [grammar](../formal/FrontierResearch/SingleSections.lean) records the coefficients in reverse order. The extra right operation is allowed even before the first section.

To see why this works, extract each section with its actual input from the shorter visible middle trace. Freeze that input independently to X. Substitution back reproduces the previous input, which may itself contain X. This is valid because the coefficient is old. Now extract H(a) X from the innermost application of the section. All these traces are no longer than the trace after the initial U step. Thus H(a) returns or reduces to U. Apply the preceding argument to this section, using H(a) throughout as the internal constant. It gives the relation ⇝ to the section's input. Compose sections and use the induction alternative for the specified trailing coefficient in the c reducing to U case. [SingleSection](../formal/FrontierResearch/SingleSection.lean) handles the independent replacement and [SingleSections.blocked](../formal/FrontierResearch/SingleSections.lean) makes the membership requirement explicit.

## Why all projections and open exchange still fall short

Let J = r+2, M = m+r and use literal copies throughout. Thus ρₐ(x) = (aᴶ x) a, with aᴶ denoting unary iteration. Write

    W(a,b) = U a ([m]b),       Z₀(b) = b,      Zᵢ₊₁(b) = W(K,Zᵢ(b)).

Since ρ_K(x) converts to [r+1]x, the term Zᵢ(b) on x delivers b ([(r+1)i]x) with ri further copies of K. For h ≥ 1 take E_h = Z_(h−1)(K). This leaves exactly h K layers around x. For E₀ take Z_M(U K). The first of the rM controls completes the U call. It supplies M+1 arguments. Together with rM−1 remaining controls this removes exactly (r+1)M layers. All outer terms are K or two-argument prefixes of U, hence expose an actual binder. [SingleDifference.all](../formal/FrontierResearch/SingleDifference.lean) uses conversion under that binder to obtain the closed projection representatives.

With an older name f, use

    L(f) = Z_(r+1)(W(E_m,W(U f,E_((r+3)r)))).

On x, the first middle operand transforms [(r+1)²]x into [JM]x, since (r+1)²+Jm−1 = JM. The second call uses E_((r+3)r) to discard both groups of r controls and the r(r+1) from Z. This leaves ρ_(U f)([JM]x). For arbitrary y, each layer U f y acting on one more operand exposes y with M+1 operands ending in f. Iterating J times and supplying the final D gives JM+1 operands ending in f. The padding leaves exactly x f. The formal parameter r in [SingleSeparation](../formal/FrontierResearch/SingleSeparation.lean) is one less than the trailing length used here.

This is precisely the open exchange premise of [C047](../research/claims/C047.md). If open composition were available too, that theorem would give completeness, contradicting the closed exchange obstruction. No abstraction over arbitrary old names was assumed.

## Finite checks and limits

The [direct checker](2026-12-14-single-return.py) substitutes the literal body in every step. It probes the visible alternatives on 54 rules, including nonliteral coefficients, extra right operands and words of weight above r. A head that is inert and different from X cannot be repaired by extension. For partial results the checker tries 16 extra K operands. All limit cases are UNKNOWN. The sample also treats p reducing to U separately. The [counts](../results/single-return.txt) include two controls outside the hypotheses. Both can expose X on one stack and F on another, refuting the auxiliary dichotomy there. They give no positive classification. The final seven rows check the projection and open exchange programs with distinct surplus inputs. Only the proofs quantify over all programs and all lengths.

The general [one-repeat problem](../research/questions/Q004.md) is **open**. Can a word ending in L after an internal D supply the required change of head? The two-slot argument no longer applies at that endpoint.
