# A decision for words with two or more leading copies

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Closed β](../research/problem.md) · [Lean theorem](../formal/FrontierResearch/SingleWordDecision.lean)

Let m ≥ 2 and r ≥ 1. Take K and

    U a b x → b {a}ᵐ ρₐ(x) {a}ʳ.

Each copy inside braces is a separate argument. Start at x and read a word w beginning with L from left to right. L replaces v by a v, D replaces v by v a. The result is ρₐ(x).

**Decision.** The pair represents every closed pure lambda term up to β exactly when all three checks pass.

1. Every prefix has at least as many L's as D's.
2. The entire word has more L's than D's.
3. Either D never occurs, or the word ends in DD followed by one or more L's.

For instance LLDDL works for arbitrarily large r, even though the total balance is one. LDDLL fails the prefix check. LLDD fails the total check and the ending check. LLDL passes both balance checks and fails the ending check. The test can scan the word once, storing the balance and finite information about its ending.

[C061](../research/claims/C061.md) proves the balance requirements. [C062](../research/claims/C062.md) excludes a final D, and [C064](../research/claims/C064.md) excludes a single D immediately before the final L-run. [C060](../research/claims/C060.md) supplies all words without D. This leaves one case. Assume both balances pass and the word ends in DD followed by k = j+1 letters L.

## The remaining construction

Let J and D count the letters and put

    d = J−D,    M = m+r,    B = M+r,    C = JM+D+1,    α = 2(M−1).

We construct closed K,U programs taking x and n arbitrary inputs to x with exactly C operands, for arbitrarily large n. This is [SingleWordProgram.action](../formal/FrontierResearch/SingleWordProgram.lean). As soon as J(n−C) > D+r, [C065](2026-12-14-single-ending.md) gives unbounded first-input projection depths, then all depths and both open tests of [C047](../research/claims/C047.md). The projection argument exhibits actual lambda abstractions. The last implication covers even targets without a normal form. We use no η.

Write [i]x for i iterations of K on x, and Uⁱ x for iteration of unary application of U. A list after a term supplies successive arguments. We use β equations throughout. With W(a,b) = U a ([m]b) we have

    W(a,b) x =β b ρₐ(x) {a}ʳ.

A chain of W's with coefficients in the indicated order applies the corresponding ρ operations in that order. Its receiver then sees the result followed by r copies of each coefficient in **reverse** order. The proof arranges for all but the first coefficient's copies to be consumed in pairs without changing the state. The remaining copies lead to x.

### Prescribing a list

An appender of length h sends any x to x with h operands. For a fixed appender A, the same list S_A works for every x. Write S_A^w for the list obtained by emitting S_A at each L and one A at each D. Then ρ_A(x) gives x with S_A^w. The list has length Jh+D and begins and ends with S_A.

Use the following [counts from C065](2026-12-14-single-ending.md#what-changes-when-the-final-d-run-contains-dd).

* ρ_K(x) gives [d]x. The prefix condition permits each cancellation.
* ρ_(U p)(x) on a trigger y gives x with C operands independent of x, beginning p,p and ending ρ_p(y),{p}ʳ. Thus H(p,q)=W(U p,U q) is a fixed appender of length h₀=C+B−1 beginning p,p. The first q triggers the inner call. See [SingleWordList](../formal/FrontierResearch/SingleWordList.lean).
* Write ρ_U(x)=Uᵏ σ(x). The part σ through the last D appends t operands without a trigger. Only the existence of t is needed. The numerical controls use t=α(J−k)+D−(number of D-runs).
* Uⁱ x on Uⁱ U,Uⁱ U gives x with 2+αi operands, also for i=0. For i ≥ 1 a pair U,U instead gives 1+αi.

Put Φ_p(x)=ρ_(U p)(ρ_U(x)). On one trigger this gives Uᵏ σ(x) with p,p and C−2 more operands. Thus replacing A by W(U,W(U p,A)) for p=Uᵏ U or U preserves every slot after its first. If we mark an initial segment of f ≥ 1 slots, the new length before the protected suffix grows by Δ or Δ−1, with Δ=JM+D+t+αk. There are 2r new fixed slots at the end. The initial segment may now depend on x. Apply d−1 such operations. The attainable initial lengths include d consecutive integers, so one equals dl. Now l wrappers W(K,−) cancel the entire initial segment and append rl copies of K. This gives [Cut_f](../formal/FrontierResearch/SingleWordCut.lean), a fixed appender starting with the protected suffix. The length added after that suffix depends only on f and the rule. For d=1 no preliminary operations are required.

Reserve the first entry of H(K,K) as a dummy. Given an appender A with one dummy followed by an already prescribed list, use Cut_(C−2) on W(U p,A). The dummy served as the trigger for the C operands above. Their last two become a new dummy and p. Thus we prepend p to the prescribed list. Read the desired list backwards, then use Cut_1. This [prescribes any finite prefix](../formal/FrontierResearch/SingleWordPrescribe.lean) of closed K,U terms, with total length known before choosing their values.

### Correcting the count

Put R=Uʲ U. Use A_s=W(H(R,K),E) of length s beginning R,R, where E is H(K,K) with 2d−1 of the preceding length increases. Thus s=Jh₀+D+|E|+r can take 2d consecutive values. Only the first two entries of A_s have prescribed values. Put P=[M]A_s. For any z,y we have U z ([M]p) y =β p z by the last copy of z. Consequently

    Φ_P(x) y  =β  (Uᵏ σ(x)) P P   with C−2 further operands
              =β  A_s (Uʲ σ(x))   with C−2 further operands.

Using R,R and then σ gives x with s+αj+t+C−2 operands. Put n₀=C−r−1. This is positive. [Choose s](../formal/FrontierResearch/SingleWordAdjust.lean) so that

    db = n₀+s+αj+t+C−3

for a positive odd b. The right side is at least d and ranges over a full residue system modulo 2d. Hence Φ_P([db]x) on n₀ operands gives exactly x.

Let L* be a fixed appender of length h, specified below, and V=U L*. For an arbitrary Z, define

    T = ρ_V(Φ_P([db](U Z))),     F = U T.

On a trigger x the first n₀ of the C slots cancel by the correction, leaving U Z on ρ_(L*)(x),{L*}ʳ. Thus T appends the [fixed list for this Z](../formal/FrontierResearch/SingleWordPayload.lean)

    S = S_(L*)^w, {Z}ᵐ, ρ_Z(L*), {Z}ʳ, {L*}^(r−1),     N = |S| = Jh+D+B.

### Four returns to F

Use one-based indices. Prescribe the following [prefix of length M+B+3](../formal/FrontierResearch/SingleWordConfig.lean) in S_(L*).

    c, c, e, {K}^(M−3), y, p, {K}^(B−1), v, K

The earlier construction supplies h independently of these entries. Set u=M+2 and i=N+u−1. Here are the values.

    Q = [i+2M−3]K,    c = U Q,    v = [h+M−5]U,    y = [N+M−3+s]U,
    A = H([N+h₀+B−2]U,K),         e = [z₀+M−4]U.
    m = 2     p = [N−u+2M−4]U,    z₀ = (J+1)N+D+r.
    m ≥ 3     p = [N−u+m−4]A,     z₀ = JN+D+h₀+r.

All these exponents are nonnegative since M≥3, B≥4, h≥M+B+3 and N≥h+B. On a list beginning with c and having a successor of slot i, the head c selects slot i and discards its successor. Indeed two U calls replace the first two inputs by 2M inputs on Q. Its padding consumes those and i−3 others. This leaves K at the indicated position. In T T the head c has the list S followed by S without its first element. The selected entry is p, leaving N−u−1 more. So T T gives [2M−3]U if m=2, and [m−3]A otherwise.

1. **F V z.** In general F (U q) z gives T q on 2M−1 further operands ending in T by two U calls. At q=L* we get c on S_(L*), then S without its first element, then those extras. Slot i is at u+B in the last S_(L*) inside S, hence v. There are h+N+2M−2 operands before selection. After selection the padding of v leaves just the last T on U.
2. **F (U P) z.** The same two calls expose P on S and the extras. Erasing M slots gives A_s on y. Then y has N+M−2+s operands ending in T. Its padding leaves U T. See [SingleWordSelector](../formal/FrontierResearch/SingleWordSelector.lean).
3. **F U z.** Two calls give T T with 2M−2 further operands ending in T. For m=2 its padding suffices. For m≥3 the extras start with m−2 copies of T. We get A T on B more operands ending in T. The first entry of A's list sees N+h₀+B−1 operands ending in T and leaves U T.
4. **F K K.** K discards one T. For m=2 we have T on ρ_T(K),{T}ʳ. For m≥3 the T T equation instead puts A on these operands. In both cases K receives z₀ operands starting c,c,e and ending T. It gives c on e and the rest. Now U Q e on the next trigger gives e with z₀+M−3 operands ending T, again leaving U T. See [SingleWordReturn](../formal/FrontierResearch/SingleWordReturn.lean).

### Exit and assembly

Let g=U ([N−B](U R)). For any sufficiently large odd a, take the W chain

    g, {K}ᵃ, U, {K}ᵇ, U, U P, V       with receiver U.

Act on x. Through the first bare U the result of the ρ operations is U Z with Z=Uʲ ([ad−t]ρ_g(x)), since σ appends t operands. The remaining operations give T. At F=U T the controls before the copies of g form three groups

    {V}ʳ {U P}ʳ,     {U}ʳ {K}^(br),     {U}ʳ {K}^(ar).

Each has even length. In adjacent pairs a first K meets K, and the other first entries accept any second entry. The four returns therefore leave F on r copies of g.

Take n=ad−t+3−spent−r further inputs where spent=B+3M−2+αj. Choose a large enough for n≥1. [F on g and one trigger](../formal/FrontierResearch/SingleWordExit.lean) puts [N−B](U R) on S with 2M−1 extra arguments. The erasures reach the first two copies of Z. Applying U R to them leaves Z with B+3M−2 operands starting R,R. Removing its j layers gives [ad−t]ρ_g(x) with spent operands. Together with r+n−2 untouched operands this gives exactly ad−t+1. The last trigger therefore exposes x with C operands. When r=1 the second input to F is the first external operand. No value condition is used on it. Increasing a by two increases n by 2d and keeps C fixed, as required.

## Checks and limits

[SingleWordDecision.decision](../formal/FrontierResearch/SingleWordDecision.lean) uses parameters m−2 and r−1 relative to the physical counts here. It proves the Boolean equivalence for every such word. [The checker](2026-12-14-single-word-decision.py) compares its results with direct string predicates on 32,767 words through length 15. It also reduces literal K,U expressions, checking three distinct extra inputs and all returns. [Two LLDDL programs](../results/single-word-decision.txt) ran uninterrupted. Seven further counts compose separately executed returns and exits with the known cost of each W stage. Those controls are independent of the proof of the unbounded action.

[Q004](../research/questions/Q004.md) remains **open**. Which parts of the decision survive with only one leading copy, or none? In particular the two leading slots used above to expose R,R are no longer available. This result also leaves general trees on the repeated letter and the outstanding last-argument probes undecided.
