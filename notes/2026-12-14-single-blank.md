# Selecting the input with no leading copy

Consider K and

    U a b x → b ρₐ(x) {a}ʳ,     r≥2.

Each of the r separate operands on the right is a literal a. The word w for ρ starts with L. Read from x outwards. L sends v to a v, D sends v to v a. Let J and D also denote the two letter counts and d=J−D.

## Theorem C073

Under [closed β](../research/problem.md), these two rules form a basis exactly when all the following hold.

1. Every prefix has at least as many L's as D's, and d>0.
2. The last two letters are not DD.
3. After deleting the prefix through the last DD, the remainder does not start LD. If DD is absent apply this to the whole word.
4. For r=2 exclude an initial LLD together with a final L and absence of DD.
5. The pair represents the closed projection λx y₁ … yₙ.x at n=⌊(D+r)/J⌋+1.

Equivalently replace 5 by one head trace. For some literal closed K,U tree p and inert distinct X,Z, the term p X with b copies of Z must reach X with l operands and J(b−l)>D+r. There is no bound on p in this statement. If d>r the gain is automatic. [SingleBlankCriterion](../formal/FrontierResearch/SingleBlankCriterion.lean) proves these equivalences. In Lean r is `s.r+1`.

Necessity uses [C061](../research/claims/C061.md), [C062](../research/claims/C062.md), [C067](../research/claims/C067.md), [C072](../research/claims/C072.md) and the definition of completeness. A realization of the projection has a bare head trace by the projection readback. The prescribed depth is the first integer strictly above (D+r)/J. Conversely the gain yields unbounded projection depths by [SingleWordDepth](../formal/FrontierResearch/SingleWordDepth.lean). That proof uses an exposed binder for the closed target. We still need both open tests from [C047](../research/claims/C047.md).

## The two layers

All-L words follow from [C060](../research/claims/C060.md). Otherwise write C=Jr+D and λ=1 at a final L or 2 at a final LD. Write [n]p for n nested applications of K to p. Each stage W(a,b)=U a b applied to x gives b applied to ρₐ(x) followed by r copies of a. Thus a sequence of stages transforms the input in order, leaving the controls in reverse order.

Apply the deleted prefix at U to obtain σ(x). It gives x with t more operands for a fixed t≥0, by [SingleInternal](../formal/FrontierResearch/SingleInternal.lean). For the empty prefix t=0. The rest v is built from A=L and B=LD, starting with A. At U these perform A(z)=U z and B(h)=U h U. Thus V(x)=ρ_U(x)=v(σ(x)).

For a nonempty prefix h of layers applied to a term, define its increment q by requiring h y on any nonempty list to give y on q more slots. A has increment r. For a B after h, write Q=ρ_h(y). Directly,

    B(h)y →* h ρ_Q(h) {Q}ʳ {h}^(r−2).

The middle term ρ_Q(h) has head Q on λ operands. Since Q on any nonempty list contributes Jq+D, B(h) works even without a trigger and has width

    j = Jq+D+λ+q+2r−2.

For r≥3 its last slot is h. For r=2 take y=[Jq+D+λ]p. Then ρ_Q(h) gives p. This uses Q under its actual arguments. No cancellation of an application is valid in general.

To expose the bottom of v, place a selector first and at least two more operands behind it. Write f(p)=[λ]p. At a noninitial A use [r] (U f(p)), where p selects the preceding layer. The first three slots become p followed by r copies of f(p). At B with r≥3, [j−1] (U f(p)) does the same starting with two slots. With r=2 the y above replaces its own slot by p,Q,Q. Write δ for the sum of the respective increases r−2,r−1,2. At the initial A, [r]K consumes three slots to recover its input and [r−1]K consumes two.

The pair of stages U,U f(selector) therefore gives consecutive positive increments C+δ+t−3 and C+δ+t−2 on nonempty lists. At final LD they also work without a trigger. Indeed ρ_(U f(p)) gives C extra slots starting with p. [SingleBlankPeel](../formal/FrontierResearch/SingleBlankPeel.lean) makes the trigger restriction explicit. As in [C068](../research/claims/C068.md), acting on an appender also adds 2r controls to either count. A sufficiently deep projection gives a downward shift. The consecutive upward shifts and one downward shift give all appender and projection lengths by [SingleOneDepth](../formal/FrontierResearch/SingleOneDepth.lean).

## Exchange and selection

For any term p built using K,U and the older names, delayed exchange of length l sends a fresh x followed by l arbitrary terms to x p. At a final L use [SingleOneDelay.delayed](../formal/FrontierResearch/SingleOneDelay.lean) with the last slot of ρ_(U p) on one trigger. At final LD take d−1 stage pairs and choose their increments to make C−1 plus their sum a multiple cd of d. Before them, c stages K pad the input by cd. Follow them by U p and consume the controls and the l extra operands by a projection. The final slot p remains. See [SingleBlankDepth](../formal/FrontierResearch/SingleBlankDepth.lean).

A selector of width i sends v(x) applied to the selector and i arbitrary operands to p x. Choose i **before** choosing p. The initial A admits width one with [r]p. Each additional A and each B at r≥3 allows arbitrarily large widths by handing its predecessor to a delayed exchange. At r=2 a B can pass to any predecessor admitting arbitrarily large widths by the Q calculation, which adds two spare operands. This leaves the first B immediately above the initial A at r=2.

* At final LD take y=[C]Q₀. Then ρ_(U x)(y) converts to Q₀. Use for Q₀ delayed exchange of length l+3 supplying [r]p. On J(l+2)+2−D total inputs, ρ_Q₀(U x) gives U x on [r]p and one trigger. Each L consumes l+2 net slots and each D contributes one. Prefix balance ensures enough at every intermediate step. Four slots come from the B expansion. The rest give unbounded widths.
* At final L, condition 4 forces an earlier DD in this case. In ρ_(U x)(y) on one trigger, the second D of that pair leaves a literal U x at a fixed position. The other slots can depend on the trigger. If i precede that slot and j follow, take y=[i]q with q a delayed exchange of length j+3+l supplying [r]p. The B expansion adds four slots behind the selected occurrence, leaving exactly one trigger after the delay.

[SingleBlankReach](../formal/FrontierResearch/SingleBlankReach.lean) proves this exhaustive split. It uses the grammar of C072 only when both of these special constructions are unavailable.

## Composition

Say T can be passed if for each l and any older p, some older q sends x with l more arguments to p (T(x)). The packing operation of [SingleWordChain](../formal/FrontierResearch/SingleWordChain.lean) sends x to [Jh]x at a receiver with Jr controls, for any h≥0. Use h=0 as often as needed to create spare slots.

To pass σ, send V(x) to delayed exchange supplying the selector of width i. First pack i times at h=0, so the number of spare slots always suffices. This construction works for any receiver p. Repeating it J times at input [Jt]x consumes precisely that padding. This gives passage of x itself. Passing V is now immediate from its stage U and a receiver that consumes r additional slots.

For an older g, construct an appender a of width b=1+iJr whose first slot is arbitrary, by immediate exchange and i packs. Then ρₐ(V(x)) gives V(x) with Jb+D slots starting with that entry. Choose it to be the width-i selector, with receiver passing σ(x) unchanged to g after consuming Jb+D−1−i extra slots. This gives g (σ(x)). Pass V to the stage a whose receiver passes its input to an arbitrary p after r additional slots. Thus g∘σ can be passed. **Nest this operation outside** J−1 more copies of σ before correcting the padding. This gives g x at p for any requested delay.

Taking p=f and delay zero proves open composition. Together with exchange, [SingleUniform.two_tests](../formal/FrontierResearch/SingleUniform.lean) gives completeness for all closed untyped targets including divergent terms. The programs use only literal older trees. The proof never needs η.

## Evidence and boundary

The [direct evaluator](2026-12-14-single-blank.py) builds the two selectors, delayed exchange, prefix and identity passages and full composition. It assumes Eₕ x → [h]x for the projections established after the gain. [Ten checks](../results/single-blank.txt) include both special first-B selections, consecutive B's, widths above two, and nonempty deleted prefixes. Run `python3.12 notes/2026-12-14-single-blank.py`. These controls test the conditional construction only. The Lean proof includes the derivation of all projections from the single one.

The next question is whether every word passing the first three tests in this range admits the gain, even when the fourth test fails. The general problem [Q004](../research/questions/Q004.md) is **open**.
