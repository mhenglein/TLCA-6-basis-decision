# A decision for every literal word with a trailing copy

Use K and U a b x → b {a}ᵐ ρₐ(x) {a}ʳ, m≥0, r≥1. Braces denote separate arguments. Read the word of ρ from x outwards. L replaces v by a v, D replaces v by v a, and the word starts with L. Completeness means expressibility of **all closed pure terms under β**. The number m+J+D+r of occurrences of a is unbounded. Here J and D count the two letters, P=J+D, d=J−D.

[SingleUnitDecision.all](../formal/FrontierResearch/SingleUnitDecision.lean) decides this class. Its second argument is r−1. Check all prefix balances J−D≥0 and require d>0. Then apply one row of the table. The suffix in the table begins just after the last DD, or at the start if DD is absent.

| Leading copies | Further conditions for a basis |
| --- | --- |
| m≥2 | Either no D, or the word ends in DD followed by one or more L's. |
| m=1 | No terminal DD and the suffix does not begin LD. |
| m=0 | Apply the m=1 checks. At r=1 exclude the one-letter word L and exclude a last multiple D-run of length exactly two. At r=2 exclude an initial LLD with no DD and a final L. |

For example `LLDL` at m=0 succeeds at r=1 and r≥3, yet fails at r=2.
Here `LLDDL` fails at r=1 and succeeds at r=2. Only the last run of **two or more** D's matters for the length-two exclusion, even if single D's occur later.

The cases [m≥2](2026-12-14-single-word-decision.md), [m=1](2026-12-14-single-cycle.md) and [m=0,r≥2](2026-12-14-single-zero.md) are previous results. We prove the missing case m=0,r=1. Necessity is [prefix balance](2026-12-14-single-word.md), [the ending obstruction](2026-12-14-single-ending.md), [the short-block exclusions](2026-12-14-single-short.md) and [the all-L decision](../formal/FrontierResearch/SinglePowers.lean). The last result also supplies sufficiency without D. Assume D≥1 below. In particular J≥2.

## The last group always returns its child

Write the word as u followed by g≥1 groups L (LD)*. Split at the last DD. Since the suffix neither ends in DD nor starts LD, it has this form. The excluded double run ensures u is empty or ends in DDD. Each group adds one to the balance, so g≤d and P≥g+2.

Write σ(x) for the prefix u with coefficient U. It gives x with a fixed number t of operands, whose values can depend on x. Take t=0 for the empty prefix. For the triple D argument let F be an inert marker. Call p strong if p y z reaches F with at least two operands for all y,z. For each earlier prefix h at U on F, both h and h U reach F with at least two operands when given a strong first operand and an arbitrary second. Here are the induction steps in [SingleSoleTriple](../formal/FrontierResearch/SingleSoleTriple.lean).

* At U p the first operand becomes head on two inputs. At U p U use the two calls
  `U p U v z →* p ρ_(ρ_p(v))(z) ρ_p(v)`. For strong v the first new operand is strong by [preservation](../formal/FrontierResearch/SingleHeat.lean), so apply the induction hypothesis at p. The base p=F is immediate.
* At a right extension h U the first conclusion is inherited. For h U U use the strong conclusion of the same preservation lemma.
* In U p U U U the same two calls work because ρ_p(U) is strong by that lemma, including p=F by direct inspection. Additional D's preserve exposure. Substituting x into this particular path gives the uniform t.

Set λ=1 for final L and λ=2 for final LD. Write [j]p for j applications of K around p. Then ρ_([λ]p)(x) gives p. On y,z each group sends y to q+1 operands, the last being the term just below that group. L alone gives q=1. Appending LD changes q to (J+1)q+D+λ. Indeed put Q=ρ_h(y) for the current h. The two calls above give h ρ_Q(z) Q. Applying the induction hypothesis to h leaves the last child intact. The λ+q entries before it trigger Q, with each L adding q and each D adding one. See [SingleSoleLast](../formal/FrontierResearch/SingleSoleLast.lean).

Choose a selector from the inside out. Start with [q]p on the first group. At each further group replace the current selector v by [q](U ([λ]v)), using that group's q. Applied to the full grouped term, this selector and g more operands give p σ(x). The last-slot calculation passes the child to the next receiver. Each noninitial group consumes three entries and restores two, the next selector and its padding. The initial group consumes two. Thus the number g of further operands is fixed independently of p.

## Three choices suffice for arbitrary corrections

A stage p replaces x by ρ_p(x). Nesting U p around a receiver runs a stage, leaving p after its transformed input. In a sequence the controls appear in reverse. The [stage lemma](../formal/FrontierResearch/SingleSoleStages.lean) initially tracks only their number. For each old receiver it constructs an old tree, allowing the older names of an open test, never the fresh x.

Let S=U (U K) (U K), which appends P+2 entries. Use two stages U, U ([λ]v), where v is the selector for p. On one trigger the second stage supplies P+1 entries to the result of the first, beginning with v. The selector gives p σ(x) with P−g more. Choose p from K, U K, S. On the child and one other entry the respective outputs have 0, 2, P+3 operands after the child. Relative to the original trigger this gives three increments

    δ = t+P−g−2,       δ+2,       δ+P+3.

They work with any nonempty incoming list. In particular δ=0 is permitted. Denote the corresponding stage pairs by Φ₀, Φ₂, Φₛ. By balance, a K stage pads the input by d. Consequently

    Φ₀, then D+1 copies of Φ₂            gives L=(D+2)δ+2D+2,
    K, Φₛ, then D+1 copies of Φ₀         gives L+1.

The initial K erases d of the supplied entries. The difference follows from P−d=2D. The two sequences have different numbers of stages. For a cut of n≥1 choose 0≤i<d with n+(d−1)L+i=db. Run b K stages followed by d−1 sequences, i of the larger kind. On exactly n operands this transformation gives the input back. Further operands pass through. For n=0 do nothing. [SingleSoleCorrect](../formal/FrontierResearch/SingleSoleCorrect.lean) calls this operation a correction. Denote it by Corr(n).

## Compile both directions of application

[Put(p)](../formal/FrontierResearch/SingleSolePut.lean) gives x p on x. At terminal LD use Corr(P−1), U p. The last D supplies a trigger internally and the P slots end in p. At terminal L use H(p)=U S (U p), an appender of width N=J(P+2)+D+2 ending in p. Use Corr(JN+D−1), H(p). In both cases the number of stages is independent of p.

[Apply(f)](../formal/FrontierResearch/SingleSoleApply.lean) gives f x. First Corr(t), U supplies the grouped word with x below it, since σ consumes exactly t. Now use Put to append the selector for f and g copies of K. Here again the length is independent of f.

We still have to absorb the controls. Some LL must occur since a balanced word without LL alternates and a mixed such word starts LD. Pick any LL. On a trigger, ρ_(U x)(p) supplies P+1 operands to p with x twice consecutively there. The two calls give an initial segment, x,x and the remaining entries. If i precede the pair and j follow it, run

    Apply(U), Apply(U), Put(K), Put([h]K), Put(K), Put(K), Put(K).

This gives ρ_(U x)([h]K) on three triggers. With h=i or i+1 the result is x on j+2 or j+1 operands. Two extra triggers handle even j=0. The lengths agree. Thus [SingleSoleShift](../formal/FrontierResearch/SingleSoleShift.lean) gives consecutive positive increases of appender lengths after accounting for the controls.

Given unbounded projection depths we have a positive downward shift and the seed S. The two upward shifts become periods and their difference is one. Every appender length follows, then every closed projection by [SingleOneDepth](../formal/FrontierResearch/SingleOneDepth.lean), including identity. A projection of depth equal to each stage count now absorbs its controls. Use Put(f) for exchange and Apply(g′), Apply(f) for composition. [SingleUniform.two_tests](../formal/FrontierResearch/SingleUniform.lean) concludes completeness.

[SingleSoleCriterion](../formal/FrontierResearch/SingleSoleCriterion.lean) thus leaves exactly one closed projection, at depth ⌊(D+1)/J⌋+1. A single gain n→l with J(n−l)>D+1 suffices by [amplification](../formal/FrontierResearch/SingleWordDepth.lean). At d≥2 K already gives 1→0. The remaining d=1 has just one group and needs depth two.

## The two-state construction for d=1

All positions below are **zero-based**. Now P is odd, K pads by one, and Bp(v)=U K (U v) sends x to x v. For any appender F with fixed list S_F, let S_F^w replace each L by S_F and each D by F. Then ρ_F(x) gives x on S_F^w. At final L, P−1 K stages and Bp(v) append v. At final LD use P−1 K stages and U v. Therefore [SingleUnitFill](../formal/FrontierResearch/SingleUnitFill.lean) programs any n entries, with receiver Bp(K), in width h=1+n(P+1). The unused entries include the reversed controls.

Let b be the length of the initial L-run. Set

    A=P+10,     Z=A+8,     I=P−1−λ,     n=Z+1,
    q=[A−2]K,   B=Bp(q),   V=Bp(B),     R=U V U.

Use two such width-h appenders L,F. For varying X and v put

    Y=U L (U X),      H(v)=U F (U v),
    S_Y=S_L^w, ρ_X(L), X,          S_H=S_F^w, ρ_v(F), v,
    N=Jh+D+2,         E=S_Y^w,        Q=JN+D,       W=J(Q+2)+D+2.

Both S_Y and S_H have length N. E has length Q. Their first n entries come from the corresponding programs. Use the [following entries](../formal/FrontierResearch/SingleUnitTable.lean), taking [A]K at every other position.

| List | Position | Entry |
| --- | --- | --- |
| L | 0 | K |
| L | 1 | [Z−1]K |
| L | j=A−1−2λ | [N+P−j−3]R |
| L | A and A+2 | [Q−A−1]U and [Q−A−3]U respectively |
| L | A+4 | [W−A−7]R |
| L | Z−1 | [(b+1)Q−Z−3+P−1]R |
| L | Z | [W−Z−3]R |
| F | j=A−1−λ | [N+P−j−2]R |
| F | A+2 | [N+W−A−6]R |

### Switch and output lists

Let Z₀=U Y. Set Z₁=Z₀ B at terminal L or Z₀ V at terminal LD, and Gᵢ=U Zᵢ V. Either B or V on E gives [1]U. Indeed the first entry K leaves q or B on E from position 2. In the B case E₂ receives q first. The resulting selectors reach positions A and A+2 respectively. Thus for either two letters a,c from B,V,

    U Y a c →* a ρ_Y(c) Y =β c E (q or B) Y =β U Y.

The P entries emitted by V are B,V, ending in the letter used for Z₁. Removing pairs gives R Zᵢ =β G_(1−i) on the terms themselves. See [SingleUnitSwitch](../formal/FrontierResearch/SingleUnitSwitch.lean).

Gᵢ on y gives ρ_(Zᵢ)(y) B Zᵢ. Its output list ends in Zᵢ. For G₁ the list begins E and has length W since Z₁ appends E, one entry and Y. For G₀ the length is P+2. The list begins C,Y where C=[P−1]R. To see this, the first D fixes the trigger of the initial b letters L. [SingleUnitFront](../formal/FrontierResearch/SingleUnitFront.lean) gives the first entry as U Y on b copies of E. The first two arguments expose E₀ ρ_Y(E₁) Y, hence E₁ on E and bQ−2 further entries. E₁ selects E at Z−1, discards its successor and leaves (b+1)Q−Z−3 entries, returning C.

### Six resets

For each c among K,U,H(v) prove Gᵢ c =β R Zᵢ, hence a switch. A selector [j]K on a list takes entry j and drops its successor. When that entry is [p]R and the total length is j+2+p+1, exactly the last argument remains for R.

* On G₁, K leaves E₀=K on entries from 2 onward. This leaves E₂=[A]K on entries from 4 onward, selecting A+4. U puts E₁ on two arguments and the list from 3 onward, selecting Z. H(v) gives K on S_H followed by the list from 1 onward. This gives [A]K on the combined list from 2 onward, selecting A+2. Use total lengths W,W,N+W−1 respectively. These are the [three long resets](../formal/FrontierResearch/SingleUnitLongReset.lean).
* On G₀, K leaves C to discard the P−1 intervening entries before Z₀. U gives Y ρ_C(z) C followed by the list from 3 onward, where z was at position 2. Thus [I]R acts on S_Y, C and that remainder, of total length N+P. H(v) gives C on S_H and the list from 1 onward, of total length N+P+1.
* In the last two cases R now gets entry I of S_Y or entry P−1 of S_H. Call this entry p. In either case ρ_V(p) gives [A−P]K. Ordinarily p=[A]K. The only exception is I=0 at LLD, when K B B V gives B V, then V q, then q B, hence [A−3]K. Consequently R p y gives [A−P−λ−2]K on any y. Counting from just after these two entries selects A−1−2λ or A−1−λ respectively. The programmed padding leaves exactly R Z₀. See [the short resets](../formal/FrontierResearch/SingleUnitShortReset.lean).

An exit g=Bp([N−3]K) on G₁ selects entry N−1 of E, namely X. This leaves e=W−N−1 operands.

### Startup and gain

[Apply(f)](../formal/FrontierResearch/SingleUnitStart.lean) now uses only the three allowed kinds of controls. Run t K stages, U, Q−2 K stages, H(v). The first part leaves the unique group on x. The remaining stages apply this group to the last two entries of S_H^w. At terminal L take v=[2]f. These entries are [1]f and v, so U x ([1]f) v gives f x. At terminal LD take v=[q′]f with q′ the width q of this group in the last-slot calculation. The entries are v,H(v), and the last-slot calculation again gives f x. The length of Apply is t+Q.

Run the stages

    g, c copies of K, Apply(U), Apply(U L), Apply(U)

with receiver R. Set c=e+n₀. Choose n₀ arbitrarily large with c+3(t+Q) even. For input x the last three calls build Z₀ for X=[c]ρ_g(x). The first receiver call gives G₁. The actual reversed controls use an even number of resets before g, so the exit reads X. Its e remaining operands and n₀ further operands uncover ρ_g(x). This gives x with P operands. Further arguments pass through. Thus [SingleUnitAction.action](../formal/FrontierResearch/SingleUnitAction.lean) gives n₀→P. Taking n₀≥P+D+2 ensures J(n₀−P)>D+1 as required.

In all cases the projections use actual exposed binders via [SinglePump](../formal/FrontierResearch/SinglePump.lean) and [SingleWire](../formal/FrontierResearch/SingleWire.lean). The application calculations alone would not identify the closed abstractions under β. No η principle is used.

## Independent checks and limits

* [Compare Lean with a separate word test](2026-12-14-single-unit.py) for every word through length 15, m=0,1,2,5 and physical r=1,2,3,7. All [524,272 comparisons](../results/single-unit.txt) agree.
* [Direct K,U evaluation](2026-12-14-single-sole-controls.py) checked [138 components on ten words and both open tests on eight](../results/single-sole-controls.txt). It also applied each receiver to an inert head and distinct fillers at the exact required depth. The two d=1 samples here stop at components. A wider version of the two receivers for LLLDDDLLDL hit the 1,200,000-step limit. Those trials are unknown. The saved witnesses use a smaller valid width.
* [Four complete gain programs](2026-12-14-single-unit-controls.py) checked [6→3, 10→5, 12→7 and 16→9](../results/single-unit-controls.txt). Each used distinct fillers with zero surplus, verified every reset and all P final operands. Memoization counts repeated contractions. The largest program used 55,159 stages and 3,392,519 distinct graph nodes. These are reductions by congruence, including work under pending applications. They test the gain before amplification.

The computations check examples independently of the general proof. The decision assumes a literal coefficient at every L and D, bare leading and trailing copies, and at least one trailing copy. [Arbitrary trees](../research/questions/Q004.md) remain **open**.
