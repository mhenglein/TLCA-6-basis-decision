# One leading copy, at least two trailing, last letter L

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Lean statement](../formal/FrontierResearch/SingleRackProgram.lean)

Take K and U a b x → b a ρₐ(x) {a}ʳ with r≥2. Braces denote separate operands. Read the word from x outwards, starting with L, where L(v)=a v and D(v)=v a. Use [closed untyped β-conversion](../research/problem.md).

**Theorem.** Suppose the final letter is L. The pair is complete exactly when all prefix balances are nonnegative, the total d=J−D is positive and the suffix after the last multiple D-run does not start LD. J counts L and D counts D. A multiple run means at least two consecutive D's. If there is no such run, test the whole word as the suffix.

The [terminal-D proof](2026-12-14-single-ld.md) gives the companion decision for all words, including the extra exclusion of terminal DD. Neither proof assumes a projection as an additional primitive.

## A sufficient action

[C068](2026-12-14-single-one.md) gives necessity. A word without D is settled positively by [C060](../research/claims/C060.md). Otherwise J≥2. It suffices to produce closed K,U programs taking x and arbitrarily many further inputs to x on a fixed number of operands. Indeed with input count n and residual count l, eventually J(n−l)>D+r. [SingleWordDepth.deepen](../formal/FrontierResearch/SingleWordDepth.lean) gives unbounded closed projections and [SingleOneCriterion.sufficient](../formal/FrontierResearch/SingleOneCriterion.lean) finishes the proof, including divergent targets.

Put M=1+r, B=M+r, C=JM+D and [i]x=K iterated i times on x. As in C068, W(p,q)=U p (K q). A program with coefficients p₁,…,pₙ and receiver b is W(p₁,W(p₂,…W(pₙ,b)…)). It delivers x transformed by ρ for those coefficients in order, followed by r copies of each coefficient in reverse block order. We call those copies the controls.

A fixed appender L₀ of length h gives L₀ x =β x S₀ for one list S₀ of h entries. For a list S and coefficient a, write S^w for concatenating S at each L and the single a at each D, in word order. Thus ρ_(L₀)(x) gives x (S₀)^w. For a general appender of length h its list may depend on x. We need fixed appenders for the programmed entries.

### Prescribing the beginning of a list

Use H(p,q)=W(U p,U q). From the [one-trigger calculation](../formal/FrontierResearch/SingleRackStart.lean), ρ_(U p)(x) y gives x with C+1 fixed entries beginning p. At last letter L the list ends ρ_p(y),{p}ʳ. With H(p,q) the trigger is q, yielding a fixed appender starting p and of length C+B.

We may cut any positive f entries from the beginning of a fixed list, at the cost of adding a tail whose length depends only on f and the rule. To see this, replace a fixed appender A by W(U,W(U P,A)) using the two phase choices of C068. Each phase acts on the first available entry. The length before the part to be preserved increases by s or s+1 for the same s as there. All entries beyond this prefix persist, followed by 2r more fixed controls. The leading entries can now depend on the input. Use d−1 phases, taking the larger increment i times so that f+(d−1)s+i=db with 0≤i<d. Prepend b stages K. Their db wrappers erase the full leading segment. The additional tail length is 2r(d−1)+br. This [cut](../formal/FrontierResearch/SingleRackCut.lean) works even at d=1.

Start with H(K,K) and keep the first entry as a dummy. To insert p after a dummy, use W(U p,A). The old dummy triggers C+1 entries ending p. A cut of C−1 leaves a new dummy and p before the old remaining entries. Insert a requested prefix in reverse order and make one last cut of one entry. Thus the total length h can be fixed before choosing any of the requested values. The [formal construction](../formal/FrontierResearch/SingleRackPrescribe.lean) also treats terminal LD, where ρ_(U p)(x) alone appends C entries ending p. In that case the same C−1 cut prepends p directly and no dummy is needed.

### Getting the input into the list

Use the C068 decomposition. At coefficient U the removed prefix through DD gives H₀(x), with H₀(x) giving x on t operands. For an empty prefix H₀(x)=x. The remaining pieces A(v)=U v and B′(v)=U v U begin and end with A. Write ρ_U(x)=U Z(x). The gain from passing a selector down through all pieces except the first is g, a sum of M−2 for each A and M−1 for each B′ after the first piece.

We require two selectors.

* Choose R so that Z(x) R with B+3M−3 further operands gives x with e operands, for a fixed e. For a single A take R=K and e=t+B+3M−2. Otherwise pass the selector through the shorter sequence using the C068 lifting rule with innermost [M]K. The first A then gives K H₀(x) after one trigger and K discards the next entry. This gives e=t+B+2M−3+g.
* For a general appender E of length s′ use the innermost selector [M]E instead. Lift over the entire sequence to obtain P=[M]Q. With a single A, Q=E. Otherwise Q=U p for a suitable closed p. In either case Q x y gives x with ℓ+1 operands, where ℓ=s′ or M respectively. For n₀=C−r the phase Φ_P(x)=ρ_(U P)(ρ_U(x)) on n₀ further operands gives x with n₀+C+g−2+t+s′ operands. Indeed the first trigger gives C+1 entries beginning P. Remove P, gain g, and consume one more trigger at the innermost selector.

Use H(K,K) and 2d−1 increases of C068 to choose s′ among 2d consecutive values. Choose the unique residue giving

    db = n₀+C+g−2+t+s′,    b odd and positive.

Thus Φ_P([db]x) on n₀ operands gives x exactly. See [layer removal](../formal/FrontierResearch/SingleRackLayer.lean) and [calibration](../formal/FrontierResearch/SingleRackTuning.lean).

Take the fixed appender L₀ of length h constructed above. Given a term Z, put V=U L₀ and

    T = ρ_V(Φ_P([db](U Z))),       F = U T.

T is a fixed appender for this choice of Z, with list and length

    S = (S₀)^w, Z,ρ_Z(L₀),{Z}ʳ,{L₀}^(r−1),      N=Jh+D+B.

Indeed the last letter supplies ρ_(L₀)(y),{L₀}ʳ after n₀ entries. Calibration leaves U Z to act on the first two remaining entries. See [SingleRackValue](../formal/FrontierResearch/SingleRackValue.lean).

### Five returns

All printed positions are one-based. Lean counts from zero. Put u=2M+6, i=N+u−1, t₀=JN+D+B, λ(n)=n−i−2. Prescribe through u+B+2 in S₀, with K in unused positions. The values may depend on h.

| Position | Value |
|---|---|
| 1, 2 | c=U ([i+2M−3]K) |
| 3 | e₀=[t₀+M−4]U |
| M+1 | y=[N+M−3+ℓ]U |
| u−M, u−M+1 | α=[λ(t₀+M−2)]U |
| u | p=[λ(2N−1)+r−1]U |
| u+B | v=[λ(h+N+2M−2)]U |

M≥3 separates all positions. On n entries starting with c, the head c selects entry i and erases its successor. Indeed with Q₀=[i+2M−3]K, two U calls on c c z give Q₀ on 2M entries. The remaining i−3 erasures skip from the third to the i-th entry. K discards its successor, leaving n−i−1 more entries. In particular [λ(n)]U selects the final one when it is beyond that successor.

1. F K z gives T {T}ʳ. In T T the selector c receives S followed by S from its second position onwards. There are 2N−1 entries. Selection of p leaves [r−2]U. The remaining r−2 copies of T return F.
2. F U z gives z on S^w,T,ρ_T(T),{T}^(2r−1), in all t₀ entries. For z=K the first two entries reduce to c. The next U call gives e₀ on t₀+M−3 entries ending T, hence F.
3. For z=U the second c receives c,ρ_c(e₀),{c}ʳ then the original list from position four. The total is t₀+M−2. The second S in S^w starts at N+1 or N+2 since the word begins LL or LDL by prefix balance. Thus the selected entry is one of the two α's and we return to F.
4. F (U q) z gives T q with 2M−1 further entries ending T. At q=P the M erasures leave Q on y. Now y has N+M−2+ℓ entries ending T, returning F.
5. At q=L₀ the initial c receives S₀, then S from the second entry, then the 2M−1 extra entries. The original S ends with S₀ followed by B entries. Thus position i is the v of this final S₀. The list length h+N+2M−2 gives F.

The [selector proof](../formal/FrontierResearch/SingleRackSelect.lean), [position proof](../formal/FrontierResearch/SingleRackLayout.lean) and [two U cases](../formal/FrontierResearch/SingleRackReturn.lean) track the lengths and actual surviving entries.

### Exiting

Put g₀=U ([N−B](U R)). For arbitrarily large odd a use receiver U and coefficients

    g₀, {K}ᵃ, U, {K}ᵇ, U, U P, V.

We obtain F with Z=Z([ad]ρ_(g₀)(x)). Process the reversed control blocks before g₀ in pairs, first V and U P blocks, then two groups of U followed by an odd number of K blocks. Each group has even length. A leading U meets U or K and every other first control allows any partner. All these controls return F.

On g₀ and one trigger, skip the N−B entries at the beginning of S. The U R call yields Z R with B+3M−3 further operands. This gives [ad]ρ_(g₀)(x) with e operands. Supply n=ad+3−e−r external operands. Including the r−2 remaining g₀ copies there are ad+1 operands, leaving one trigger at ρ_(g₀)(x). This gives x on exactly C+1 entries. The [exit](../formal/FrontierResearch/SingleRackExit.lean) and [full program](../formal/FrontierResearch/SingleRackProgram.lean) are proved with no bound on n.

[Seven controls](../results/single-rack.txt) use [literal K,U reductions](2026-12-14-single-rack.py). Four run the entire chain, including d=1 and both possible second letters. Three combine separately executed returns and exits with the two steps per W. All retain three distinct surplus operands. These finite checks are independent of the conversion proof.

**Next question.** With only one trailing copy, d=1 is the remaining balance after C068. The return at K here requires two copies. Can one consume a single control instead? The general [Q004](../research/questions/Q004.md) remains open.
