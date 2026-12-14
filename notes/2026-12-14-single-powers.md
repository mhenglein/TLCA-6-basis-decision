# Deciding all the repeated-first powers

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Direct reductions](2026-12-14-single-powers.py)

**Theorem.** Let m ≥ 0 and J,r ≥ 1. For K and

    U a b z → b {a}ᵐ (aᴶ z) {a}ʳ

the only negative instance is m = 0, J = r = 1. The order of the binders matters. Putting b first always fails by [C042](../research/claims/C042.md). Use [closed untyped β-conversion](../research/problem.md), including all closed targets without normal forms.

The [Lean classification](../formal/FrontierResearch/SinglePowers.lean) and this ordinary proof use the earlier results [C044](../research/claims/C044.md), [C054](../research/claims/C054.md) and [C055](../research/claims/C055.md). The [direct checks](../results/single-powers.txt) are finite controls. The case r = 1 follows from C044 for J > 1 and C055 for J = 1, including the parity exclusion. C044 also handles all J > r. In the rest of this note r ≥ 2 and 1 ≤ J ≤ r.

## Strategy

All applications associate left. Write {a}ᵐ for a list of m operands, aᴶ z for repeated unary application, [d]z for Kᵈ z, and Sᵏ for k concatenated copies of a list. Positions start at 1. All capital letters introduced as programs below are finite trees on K,U after expansion, except for intermediate values explicitly depending on an input. All equalities of actions can be read as β-conversions.

We will construct a closed D such that D x with n arbitrary further operands gives x with k operands, where n−k > r. This is [SingleNet.Action](../formal/FrontierResearch/SingleNet.lean). In that formulation the arbitrary applications may be interspersed with conversions. Congruence transports each conversion through the remaining applications, so the displayed action suffices. With [SingleGain.firstKit](../formal/FrontierResearch/SingleGain.lean) at m,J,r−1, the inequality implies J(n−k) > r. [SinglePump.deepen](../formal/FrontierResearch/SinglePump.lean) supplies actual closed projections of arbitrarily large depths. Choose one of depth at least r+1 and apply [SingleProject.wider](../formal/FrontierResearch/SingleProject.lean). The pump ends in U applied to two arguments and opens its last binder before using the action. No inference cancels a fresh argument, and no η rule is used.

Put W(a,b)=U a ([m]b), so W(a,b) z gives b (aᴶ z) {a}ʳ. A chain of operators a₁,…,aₗ with receiver R is W(a₁,W(a₂,…W(aₗ,R)…)). Applied to x it gives R on the successive results of applying each operator J times, followed by r copies of each operator in **reverse** block order. An appender A has A z →* z S_A with a fixed list S_A independent of z. For appenders A,B, W(A,B) appends S_Aᴶ,S_B,{A}ʳ.

The chain first hides x under a long K tower, then constructs an appender T containing the tower. A selector built into T returns the same state on the chain's control operands. A different operand g retrieves the tower. The number of newly supplied inputs needed to strip the remaining tower gives the gain. The two constructions differ in how they return to the state.

## No leading copies

Assume m = 0. For any p and y a direct induction gives

    (U p)ᵏ y w →* y (pᴶᵏ w) {p}ʳᵏ,

where the two exponents on the right mean J times k and r times k. Hence H(p,a)=W(U p,U a) appends

    p^(J²)(aᴶ(U p)), {p}^(Jr), {a}ʳ, {U p}^(r−1).

Its length is h₀=(J+2)r. Define

    h=(J+1)h₀+r,  N=J²h+(J+1)r,  t=(J+1)N,  i=Jh₀+r−1
    P=[h+t+2r−4]U,  c=[r+1](U P),  a=[i−1]K
    p=[t+2r−(Jr+2)−i−3]U,  b=[t+2r−(Jr+3)−i−3]U
    L=W(H(c,a),H(p,b)),  V=U L,  d=7r−4.

The two indices that locate p and b lie inside the first list of length N with a successor to spare. The exit below uses the final copy of that list. In particular h contains J initial H blocks and one further H block, N ≥ h+2r and t ≥ 2N, which also ensure nonnegative paddings.

### A unary state

Let Y=[Jd](gᴶ x), with g specified below. Put Z=U^(2J−1) Y and T=Vᴶ(U Z). The appender L has h slots. Expansion gives T z →* (U Z) (L^(J²) z) {L}^(Jr). Thus T appends the following N slots S.

    S_L^(J²), Zᴶ L, {Z}ʳ, {L}^(Jr−1)

They begin c w, {c}^(Jr), {a}ʳ with w=c^(J²−1)(aᴶ(U c)). Positions Jh₀+Jr+1 and Jh₀+Jr+2 contain the last p and the first b in H(p,b). The state G=U T T satisfies G z →* z S^(J+1) {T}ʳ.

Define B₁(X)=[r−1]X and Bₛ₊₁(X)=[r](U(K Bₛ(X))). For s ≥ 2,

    (Uˢ y) Bₛ(X) v w →* (U^(s−1) y) Bₛ₋₁(X) {K Bₛ₋₁(X)}ʳ.

Indeed the selector keeps the last copy of U^(s−1) y and (K Bₛ₋₁(X))ᴶ w gives Bₛ₋₁(X). At s=1 the first two operands B₁(X),v give X y y. Each nonfinal step thus adds r−2 to the operand count, and the final step consumes two.

### Returning to G

First G V gives c w (Lᴶ c) {L}ʳ S[3..] Sᴶ {T}ʳ. The r+1 erasures leave U P on the last L and S₃, giving

    L (Pᴶ S₃) {P}ʳ S[4..] Sᴶ {T}ʳ
    →* (Pᴶ S₃) S_L {P}ʳ S[4..] Sᴶ {T}ʳ.

The outer P has h+t+2r−2 operands ending in two copies of T, so this gives G.

For G K, G U and G (K Bₛ(U)) we reach U Q Sⱼ Sⱼ₊₁ with S[j+2..] Sᴶ {T}ʳ still pending.

* K leaves c w S[3..], followed by the rest. Hence Q=P and j=r+3.
* U gives c ((c w)ᴶ c) {c w}ʳ S[4..] before the remaining lists. Hence Q=P and j=4.
* K B₁(U) erases r slots. For s > 1, K Bₛ(U) erases r+1. Both give j=r+2, with Q=Sᵣ₊₁ in the first case and Q=K Bₛ₋₁(U) in the second.

The next step gives Sⱼ (Qᴶ Sⱼ₊₁) {Q}ʳ. While j ≤ Jr+1 the head c erases these r+1 operands and repeats at j+2 with Q=P. Thus we stop at Jr+2 or Jr+3, both a. The head a has t+2r−j operands. Its position i is S at index i+j−r, hence p or b. It discards a successor and the selected coefficient removes all but the last two T's. Each control therefore returns G.

### Exit and assembly

Take C=[t−Jr−1](U(K B_(2J−1)(K))), and g=U C. As for V, G g reaches C (Pᴶ S₃) {P}ʳ S[4..] Sᴶ {T}ʳ. Of the t+2r−2 operands, position t−Jr is the first Z in the final run of r copies. C uses that operand and the next, reaching Z with (J+3)r−2 operands, the first B_(2J−1)(K). After 2J−2 nonfinal steps and the last step we obtain K Y Y → Y with

    (J+3)r−2 + (2J−2)(r−2) − 2 = (3J+1)r−4J

operands. The remaining depth is (4J−1)r.

Use the chain g, d copies of K, U, U, V with receiver W(U,U(K B_J(U))). It delivers T to the receiver with control blocks V,U,U, the K's and g in that order. The receiver on T gives (Uᴶ T) B_J(U) {K B_J(U)}ʳ {U}^(r−1). Peeling yields U T T. It starts with 2r ≥ 4 operands and never needs a control from outside this display. All remaining operands are U or K Bₛ(U). The resets leave G {g}ʳ. Supplying n=(4J−2)r+2 arbitrary operands leaves n+r−1 after G g. They strip the remaining depth and supply a final argument z. Now gᴶ x z gives x with Jr+1 operands. The gain (3J−2)r+1 exceeds r, including when J=1 and both nonfinal peeling counts are zero.

## Positive leading count

Assume m ≥ 1. Put M=m+r and B=m+2r. Now (U p)ᴶ y w gives y with JM+1 operands, the last p. Indeed each step replaces one operand by M+1, leaving the final p intact. More precisely the last r+1 operands are pᴶ w, {p}ʳ. Hence V=U L puts JM−r operands before Lᴶ z in Vᴶ y z.

We want T z to give (U Z) (Lᴶ z) {L}ʳ, for Y=[Jd](gᴶ x) and Z=U^(2J−1) Y as before. This makes T append

    S = S_Lᴶ, {Z}ᵐ, Zᴶ L, {Z}ʳ, {L}^(r−1).

Write h=|S_L|, N=Jh+B and F=U T. We will return to F after **pairs** of controls. First we show how to put exactly JM−r erasures in front of U Z.

### Correcting the remainder

A stage with operator a transforms y to aᴶ y in the chain. K stages give padding in multiples of J. For e=0,1 put

    D₁(e)=[M−1+e]K,    Dₛ₊₁(e)=[M](U Dₛ(e)).

Given the first operand Dₛ(e) and two others, Uˢ y reduces as follows. For s>1 the M erasures keep the final U^(s−1) y and a U step gives that head with M+1 operands, the first Dₛ₋₁(e) because m ≥ 1. This adds M−2 operands. For s=1 the penultimate or last copy of y is selected, discarding its successor. This consumes 2+e operands in total.

A group of M K stages followed by U C transforms y to (U C)ᴶ ([JM]y), which on any operand gives y C. Prepend a U stage and take C=D_J(e). Call this group of M+2 stages a phase of kind e. With at least three operands it exposes its input with a net change of

    (J−1)(M−2)−2−e = J(M−2)−M−e

in the number of operands. The first operand was replaced by D_J(e). No property of the other operands is needed.

Let s be the remainder of −r modulo J in 0,…,J−1. Between the two U stages that form U Z and the final V stage insert a list I as follows.

* If s=0, use (JM−r)/J copies of K.
* If s>0, take l=(J²(M−2)−r−s)/J. Use l−1 copies of K, then s phases of kind 1 and J−s phases of kind 0, then a final K.

Here s>0 implies 2 ≤ J < r. We have l ≥ 1 since M−2 ≥ r−1 and J ≥ 2. After the final K, at least JM−r−J ≥ (J−1)r ≥ 3 operands meet the first phase in evaluation order. The kind 0 phases come first in that order. Every shift is nonnegative except possibly the final kind 1 shift at J=2,M=4, which is −1. Indeed for J≥3 we have M ≥ J+2, and for J=2 the shift is M−4−e. At J=2 there is only one kind 1 phase. Thus every phase has its three operands. The initial JM−r operands and the combined shifts leave Jl before deducting the K stages. This proves the advertised action of T with no leftover controls inside its list.

### Appenders with selected slots

Use H(p,a)=W(U p,U a). It appends a list of length H₀=JM+B. Expanding U a and supplying its first a to (U p)ᴶ z gives the following two consecutive parts.

1. The JM+1 operands in (U p)ᴶ z a. They begin with m copies of p and then pᴶ p when J>1, or pᴶ a when J=1. They end in r copies of p.
2. The B−1 operands {a}^(m−1), aᴶ(U p), {a}ʳ, {U p}^(r−1).

For an appender A the operation trim(k,A) is a chain of k copies of K ending in A. It drops the first Jk entries of S_A and appends rk copies of K when Jk ≤ |S_A|. The definition is literal also at k=0.

Here are the list lengths and positions, independent of all the coefficients to be chosen. Write α=1 when m=1 and J=r, otherwise 0. Call m=J=1 the short case. Put

    f = M in the short case, M−1 otherwise if J<r, and 0 if J=r
    (J−1)H₀+JM = Jq + (δ−1),   1 ≤ δ ≤ J
    h₁=H₀+f(r−J),    h₂=JH₀+B,    h₃=(J+1)H₀+r+q(r−J)
    h=J(h₁+h₂)+h₃+2r,    N=Jh+B
    u=J(h₁+h₂)+δ,    i=N+u−1,    Δ=M−δ+α.

For placeholders c,b,a,p,w,v form

    E=H(K,K),    P=W(E,U a),    Q=trim(f,H(c,b))
    R(p,w,v)=trim(q,W(H(p,w),H(v,K)))
    L=W(Q,W(P,R(p,w,v))).

The lengths of Q,P,R are h₁,h₂,h₃. In the short case Q starts c, bᴶ(U c). If J < r outside that case, Q starts with J+1 copies of c, and entry M+1 is b, since it is entry M−J in the second part of H. At J=r, Q starts with c,c if m ≥ 2 and c,cᴶ c if m=1. Thus S begins the same way as Q.

The trim in R stops in the last H(p,w), leaving δ copies of p before its second part. Consequently Sᵤ=p and S at u+1 is w if m≥2 and wᴶ(U p) otherwise. At u+B it is v, the first slot of H(v,K). All these entries lie in the first S_L, with a successor available. At u−M+1−α it is the Δ-th entry **from the end** of the final S_P. That list ends in {a}ᵐ, aᴶ E, {a}ʳ, {E}^(r−1). Since 1 ≤ Δ ≤ B−1 the entry is E if Δ<r, aᴶ E if Δ=2r, and a otherwise.

### Coefficients

The selector c=[i−1](U Q₀) on a stack of length t selects entry i. It consumes the next entry z, prepending {Q₀}ᵐ, Q₀ᴶ z, {Q₀}ʳ to the remainder. The selected entry thus has t−i+M operands with Q₀ first. To leave just the final T we need padding

    λ(t) = t−i+M−1.

Define the following numbers and terms. Square brackets around a condition give its indicator.

    k = JN+h+r−2   if m≥3
        (J+1)N+r−2 if m=2
        JN+2r−1    if m=1
    v = [λ(h+N+2M−2)]U
    b = [k+M]U in the short case, [N+2M−3]U otherwise.

Outside the short case take

    w=[λ(k)+[m=1]]U,    y=λ(k+M+α).

In the short case set w=K and y=M+1. In both cases put

    a=[y+[Δ=2r]]U,    Q₀=[y+H₀−1]U,    c=[i−1](U Q₀).

For m≥3 use a second appender A. Take the same expression as L with c replaced by [N+h+B−2]U and b,p,v by K. Keep P and w unchanged. This defines A without any reference to the p chosen below. Its length is h, its first entry is [N+h+B−2]U, and its entries at u+1 and u−M+1−α are unchanged. Finally choose

    p = [λ(2N−1)+m−2]A    if m≥3
        [λ(2N+2r+1)]U     if m=2
        [λ(2N−1)+r−1]U    if m=1.

All needed erasures fit. In particular h ≥ u+B+2 and N ≥ h+B. For each use of λ(k), either k ≥ 2N or k ≥ N+h. The short case avoids λ(k) entirely. The selector itself is always followed by at least two further operands.

### Returning to F

For any D,z the term F (U D) z gives T D with 2M−1 further operands ending in T. Indeed F feeds U D the list {T}ᵐ, Tᴶ z, {T}ʳ. The first two operands expand the call, and the leading copy of D is available since m≥1. This also covers m=1, when the second operand is Tᴶ z.

* For D=L we get c S_L S[2..] with those 2M−1 operands. The total is h+N+2M−2. Entry i is in S at u+N−h=(J−1)h+u+B. This is v. The padding leaves U T as required.
* For D=D_J(e) in a phase we have 2 ≤ J < r. After M erasures, U D_(J−1)(e) takes S at M+1 and M+2. The resulting head is b with N+2M−2 operands ending in T. Thus it gives U T too.

Now T T gives c S S[2..] with 2N−1 operands. Entry i is Sᵤ=p. Thus for m≥3 it gives [m−3]A, and for m=1 it gives [r−2]U. For m=2 we use the same selection with extra arguments.

* If m≥3, F U z expands to T {T}ᵐ (Tᴶ T) {T}ʳ {T}^(m−3) (Tᴶ z) {T}ʳ. Reducing the initial T T and erasing m−3 operands leaves A T with B more operands ending in T. Expanding A T gives its first coefficient with N+h+B−1 operands. Hence F U z returns F. Also F K z reduces to A (Tᴶ z) {T}ʳ and thus to z Sᴶ S_A {T}ʳ.
* If m=2, F U z gives T T T (Tᴶ (Tᴶ z)) {T}^(2r). There are 2r+2 extra operands after T T, giving a total of 2N+2r+1 for c. The chosen p gives F. Here F K z gives z S^(J+1) {T}ʳ.
* If m=1, F K z gives T {T}ʳ, hence F by the [r−2]U computation. Also F U z gives z Sᴶ T (Tᴶ T) {T}^(2r−1).

In the outstanding calls the head is z. Check z=K,U, with only z=U needed in the short case. The list begins with S and has length k+2. Its second block is S or S_A, except in the short case.

For z=K outside the short case, c has k operands after the first two slots. Its index i selects entry u+1 in the second block. That is w, with one additional operand precisely when m=1, so the result is F.

For z=U outside the short case, the expansion uses S₂ as head, which is c with α additional operands. Thus c has k+M+α operands and selects entry u−M+1−α of the second block. If this is a or aᴶ E, the definition of a leaves U T in either case. If it is E, the first operand Q₀ receives S_E, followed by the remaining operands. This increases the count by H₀−1, as allowed in Q₀. This too gives F.

In the short case z=U uses S₂=bᴶ(U c), so b has k+M+1 operands ending in T and again gives F.

### Closed assembly and exit

Set

    C=[N−2r+1](U D_(2J−1)(0)),    g=U C.

Choose d from 10M+20 and 10M+21 to make d+|I|+1 even. Build the chain g, d copies of K, U, U, I, V with receiver U. The value reaching the receiver is T. The subsequent operands preceding the g's are even in number, and are consumed in pairs by F.

For s=0 they come from V, K stages, two U stages and K stages. A K heading a pair meets K or U. In the short case the initial V and K blocks have length 2r together, and all 2r copies of U are paired together. For s>0, the initial V and K blocks again have length 2r together. A reversed phase has r copies of U D_J(e), Mr of K and r of U. Thus a K heading a pair again meets only K or U. When m=1 each phase has even length r(r+3), so a U never heads a pair ending in the next phase's U D_J(e). For m≥2 the U reset allows any second operand. All pairs therefore return F.

It remains to run F {g}ʳ. As r≥2, the first two operands give C S with 2M−1 more operands. After N−2r+1 erasures, U D_(2J−1)(0) receives the first two plain Z's. This puts D_(2J−1)(0) first on Z, increasing the remaining count by M−1. After 2J−2 nonfinal steps and one final step, the operand count on Y is

    e=2M+2r−2+(M−1)+(2J−2)(M−2)−2=(2J+1)M+2r−4J−1.

The remaining depth is Jd−e. Add n=Jd−e+3−r arbitrary inputs. Together with the r−2 remaining copies of g these strip the tower and supply the final z to gᴶ x. This gives x with JM+1 operands. The gain is Jd−(3J+1)M−3r+4J+3 > r since d≥10M and M≥r. This completes the ordinary proof.

## Scope

With the [simple-type grammar](2026-12-13-simple.md) and [earlier exclusions](2026-12-14-single.md), this settles the earlier repetition when the two primitives separately admit finite simple types. The [last-repeat test](../research/claims/C040.md) covers the other order of repetition under that promise. Both the one-repeat question without the typing promise and the simple-type question without the occurrence promise remain **open**.

To make the decision explicit, let n ≥ 2 be the common count of the repeated letter across the inputs being compared. When it is the final parameter, simple typing excludes every literal x x, and C040 leaves exactly A {x}ᵐ (B {x}ᵏ) for m,k ≥ 1, m+k=n and either order of A,B. For earlier repetition, C038 family 1 with an outer unary wrapper and family 3 both have the unique x wholly in the last child. [SingleStack.last_fails](../formal/FrontierResearch/SingleStack.lean) excludes them. [SingleIterate.blocked](../formal/FrontierResearch/SingleIterate.lean) excludes family 2 in either order. The remaining family 1 without a wrapper has J,r ≥ 1. [SinglePrefix.blocked](../formal/FrontierResearch/SinglePrefix.lean) excludes the order with b first. Apply this theorem in the other order.

Conversely the final-repeat positives admit a common base type for x and the result of each of the two earlier heads, giving each head as many base arguments as displayed. In the earlier-repeat family let z have type o, a type o → o and b take m arguments of type o → o, then one of type o, then r of type o → o, returning o. Thus the number of positive bodies in this intersection is 2(n−1) with the last parameter repeated, zero with the middle one repeated, and n(n−1)/2 with the first one repeated for n ≥ 3. At n=2 the first count is two and both earlier counts are zero. The counts distinguish syntax with fixed binder order. The classification imposes no typing constraint on programs or targets.

## Formal zero-leading construction

[SingleNoLead.complete](../formal/FrontierResearch/SingleNoLead.lean) proves the m=0 case for all J ≥ 1 and r ≥ 2. [SingleLift](../formal/FrontierResearch/SingleLift.lean) computes the appended lists, [SingleRamp](../formal/FrontierResearch/SingleRamp.lean) verifies both adjacent selections, [SingleSchedule](../formal/FrontierResearch/SingleSchedule.lean) proves the resets, and [SingleStrip](../formal/FrontierResearch/SingleStrip.lean) peels the U's. [SingleExit](../formal/FrontierResearch/SingleExit.lean) takes d=10r instead of 7r−4 to simplify the inequality. Set M=Jr and b=M+3r+(2J−2)(r−2). The exit delivers b−4 operands to Y. The other r−1 copies of g and n=10M+6−b−r fresh operands give 10M+1 in all. This strips the tower and supplies one argument, as required. Since b+r ≤ 7M, the gain n−(M+1) exceeds r. Seven [direct controls](../results/single-nolead.txt) evaluate the adjusted tree without invoking any appender or reset equations.

## Formal positive-leading construction

[SinglePowers.classify](../formal/FrontierResearch/SinglePowers.lean) proves the theorem for every m,J,r with the indices J−1 and r−1. The [Boolean decision](2026-12-14-single-direct.md) and its typing corollary now use this construction without any additional premise.

* [SingleCycles.choose](../formal/FrontierResearch/SingleCycles.lean) produces the correction stages. With q=⌈r/J⌉ and s=Jq−r, a nonzero s gives l=J(M−2)−q. The J phases can each lose at most one operand. Reserve two operands plus one per remaining phase of kind 1, and at least three at the start. This includes the possible negative shift at J=2,M=4.
* [SingleHarness.complete](../formal/FrontierResearch/SingleHarness.lean) needs a closed appender L, its list equation and a reset proof for **every** T with the resulting payload equation. [SingleBands](../formal/FrontierResearch/SingleBands.lean) checks the actual reversed order. The tower count is 10M+20 plus the parity of (|I|+3)r. For even r this can differ by one from the written choice. The full number of controls before g is still even.
* [SingleLayout.provide](../formal/FrontierResearch/SingleLayout.lean) uses zero-based indices. The variables loc, prior and skipN in Lean are u−1, u−M−α and i−1 here. The auxiliary appender in [SingleDesign](../formal/FrontierResearch/SingleDesign.lean) has no occurrence of the coefficient p. In the short case the unused w and y use truncated natural subtraction. The proof needs neither a second input block there nor a U K reset.
* [SinglePaired.ready](../formal/FrontierResearch/SinglePaired.lean) discharges every reset. [SingleFree.exit](../formal/FrontierResearch/SingleFree.lean) computes the remaining depth independently of all slots preceding the final payload. The [direct controls](../results/single-paired.txt) use the formal coefficients and parity convention.
