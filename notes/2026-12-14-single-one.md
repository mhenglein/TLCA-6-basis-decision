# One leading copy reduces to one projection

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Full Lean statement](../formal/FrontierResearch/SingleOneCriterion.lean)

Use K and U a b x → b a ρₐ(x) {a}ʳ with r ≥ 1, all copies separate. Read a word starting with L from x outwards, using L(v)=a v and D(v)=v a. Let J count the L's, D the D's, and d=J−D. Use [closed untyped β-conversion](../research/problem.md) throughout.

**Theorem.** First require all three conditions.

1. Every prefix has nonnegative balance and d is positive.
2. The word does not end in DD.
3. Remove the prefix through the last run of two or more D's, if any. The remaining word does not start with LD.

The pair is a basis exactly when these checks pass and the following **single closed projection** is representable.

    λx.[h]x,     h = ⌊(D+r)/J⌋ + 1.

Here [i]x stands for i iterations of K on x. Equivalently, after the checks one can ask for any closed K,U tree p such that p F {X}ⁿ reaches head F with l residual arguments and J(n−l)>D+r. F and X are inert and different. The test places no restriction on those l arguments. The probe may have any n,l. In particular d>r suffices after the checks, as then h=1 and K already works.

For example at r=1, LLDL and LLLD both work. By [C066](2026-12-14-single-word-decision.md) adding a second leading copy makes both fail. At LLD and r=1 the projection in the theorem has depth two. The theorem gives no bound on the size of a representing program.

## Proof

[C061](../research/claims/C061.md), [C062](../research/claims/C062.md) and [C067](2026-12-14-single-short.md) give the three necessary checks. Completeness gives the closed projection. Its head observation gives the stated probe at n=h,l=0. Indeed h is the least integer with Jh>D+r. This minimality concerns the inequality, without claiming that every smaller projection is insufficient in every case.

Conversely assume the checks and the probe. By [SingleWordDepth.criterion](../formal/FrontierResearch/SingleWordDepth.lean) the closed first-input projection depths are unbounded. Words without D are already complete by [C060](../research/claims/C060.md). Assume D≥1 hence J≥2. We construct all depths and both open tests of [C047](../research/claims/C047.md), including when the final letter is D.

Use M=r+1, C=JM+D and W(p,q)=U p (K q). Thus W(p,q)x gives q ρ_p(x) {p}ʳ. A sequence of stages p₁,…,pₙ with receiver b denotes W(p₁,W(p₂,…W(pₙ,b)…)). It delivers to b the result of applying the ρ operations in sequence, then r copies of each coefficient in reverse block order. Call a term an appender of length l if it sends each x to x with l arguments, possibly depending on x.

### Reading the word at U

Write H(x) for the prefix removed in check 3, evaluated at a=U, or for x if nothing was removed. There is one t such that H(x) gives x with t arguments for every x, without extra inputs. Here is the [argument for removing the two auxiliary inputs](../formal/FrontierResearch/SingleInternal.lean).

Use the inert F for x. For a nonempty prefix, [SingleSeed.holds](../formal/FrontierResearch/SingleSeed.lean) gives a head path to F on two further X's. Before adding those X's the internal expression is free of K and has at least three arguments on the spine since it ends in DD. Every internal contraction of U supplies at least three arguments and introduces no K. Therefore the head never needs either X. Formally classify the internal expression as neutral, reducible or partial. Partiality is impossible by the spine length. An internal step is also the unique next step at the larger expression. A neutral head persists and must be F. Strip the two external arguments and substitute arbitrary x for F in that fixed path. The number of operands at F supplies t. This argument also covers zero leading copies with at least two trailing, using [SingleHeat](../formal/FrontierResearch/SingleHeat.lean).

The suffix after the removed prefix is nonempty, has no DD and cannot start LD. Read it from inside out, replacing LD by B and any remaining L by A, where

    A(v)=U v,     B(v)=U v U.

The [resulting sequence](../formal/FrontierResearch/SingleOneTail.lean) starts A. Write T₀(x)=H(x), T_i(x) for the value after i pieces, and T_h'(x) for the last value ρ_U(x), using h' for the number of pieces.

The [one-trigger equation](../formal/FrontierResearch/SingleOneLoad.lean) says that ρ_(U p)(x) y gives x on C+1 slots beginning with p. Each L consumes a trigger and produces M+1 slots, and each D supplies one slot. When the last letter is L the last slots are ρ_p(y),{p}ʳ. For terminal LD the final D itself triggers the L. Then ρ_(U p)(x) with no external trigger gives x on C slots beginning and ending with p.

Each piece has a selector [b_i]p. With ε_i more arbitrary inputs the effect of T_i(x) on that selector is p T_(i−1)(x).

* At A take b_i=M and ε_i=1. The erasures select the last copy.
* At B take ε_i=0. For v=T_(i−1)(x) we have

      B(v) y =β ρ_v(y) v ρ_v(v) {v}^(2r−1).

  If v is an A piece, the first v is the trigger for the C+1 slots above. Thus B(v) is an appender of length C+M+r, ending in v. If v is a B piece of length l instead, ρ_v(y) supplies Jl+D slots and B(v) has length Jl+D+M+r, again ending in v. These are all cases since the first piece is A. Take b_i to be the resulting length minus one.

This proves the [selectors](../formal/FrontierResearch/SingleOneLayer.lean) without assuming the input to a piece closed.

### Consecutive shifts

To pass a chosen p to T₁, set P₁=p and P_i=[b_i](U P_(i−1)) for i≥2. On T_i, starting with P_i, use ε_i further arguments and then one trigger for U P_(i−1). We get T_(i−1) on M+1 slots beginning P_(i−1). The gain M−1−ε_i is nonnegative. Sum these gains over i≥2 to get g. At T₁=U H(x) the final choices

    p=K               give H(x) on r slots from two inputs,
    p=[M](U K)        give H(x) on M+1 slots from three inputs.

These choices work also when r=1. With Φ_p(x)=ρ_(U P_h')(ρ_U(x)), define s=C+g−2+t+r. On one trigger, Φ_p gives x on s+1 or s+2 slots respectively. For terminal LD the counts on zero triggers are s or s+1. Indeed the one-trigger equation gives C+1 slots beginning with P_h', or C if LD supplies the trigger. Since C≥5, every [selection](../formal/FrontierResearch/SingleOneRamp.lean) has enough operands. See [SingleOneGain](../formal/FrontierResearch/SingleOneGain.lean).

Start with W(U K,U K), an appender of length C+M+r. Extend an appender Q by W(U,W(U P_h',Q)). Q appends its slots on Φ_p and the two stages supply 2r more. The two positive increases are s+2r and s+2r+1. A deep projection E_i gives ρ_(E_i)(x)=[Ji−D]x by the balance checks, so W(E_i,Q) decreases lengths by Ji−D−r whenever enough slots are present. Fix a positive decrease. Each positive increase is then a period, by [SingleShift.both](../formal/FrontierResearch/SingleShift.lean). Consecutive periods give period one, so all nonnegative lengths occur.

To produce the actual projection E_b choose an available depth i with Ji−D≥r+b and Q of length Ji−D−r−b. Then W(E_i,Q) does the job. Its outermost U exposes a final binder, allowing the calculation under that binder. This proves [all closed projection depths](../formal/FrontierResearch/SingleOneDepth.lean) without cancelling an input.

### Delayed exchange

For g≥1 and Jg≥nD, use n≥1 stages E_g then n−1 identities. This delivers [Jg−nD]x to the receiver, followed by nr operands. The first stage gives [Jg−D]x, and each subsequent word appends D operands. Denote this chain by C(n,g,b), with b the receiver. We need L_l(f) taking x and l arbitrary further operands to x f.

When the last letter is L, use C(J−1,M+D,W(U f,E_(Jr+l−1))). The inner W receives [C]x. One trigger survives after the last projection. The C wrappers leave the final f.

For terminal LD, choose j between 0 and d−1 so that C−1+(d−1)s+j is divisible by d, with quotient b. Use b stages K, then d−1 pairs U,U P_h' of the preceding construction, choosing the larger gain j times, then U f. If the number of stages is N, use receiver E_(Nr+l) so no triggers survive. The pairs already append (d−1)s+j slots, and ρ_(U f) adds C ending in f. All but f cancel against the bd wrappers. This is [SingleOneDelay](../formal/FrontierResearch/SingleOneDelay.lean).

### Passing a value to a receiver

Suppose a construction delivers T_i(x) to an arbitrary receiver followed by c≥1 arguments, c known before selecting that receiver. At the last piece use W(U,−) with c=r. With l extra external inputs choose receiver L_(c+l−ε_i)([b_i]p). The selector now gives p T_(i−1)(x) exactly. To repeat, take the just obtained construction with l=0 as receiver in C(J,D,−). This restores c=Jr further arguments with the input unchanged.

Thus, for every delay l, we can give H(x) to any receiver exactly. We can also deliver U H(x) with a fixed positive number of further arguments. Repeat the first operation J times on [Jt]x, obtained by C(J,D+t,−). The t slots of each H erase the Jt wrappers in total. Use the first delay to absorb the initial Jr further arguments and the external delay l. This gives Q_l(p) taking x,l more operands to p x. It follows that U H(x) can be passed exactly by using Q as its receiver with the appropriate delay. Repeat the J cancellations with this final operation in place of H. This gives G(p) taking x to p (U x).

Finally take a=L_0([M]Q_(J+D−2)(g)). In ρₐ(U x) there are J+D slots, beginning with the selector. The first two give Q_(J+D−2)(g) x, which absorbs the rest to give g x. Thus G(W(a,Q_r(f))) gives f(g x). Together with L_0(f) this proves the two open tests. [SingleOnePass](../formal/FrontierResearch/SingleOnePass.lean) tracks both older names and the fresh input. [SingleUniform.two_tests](../formal/FrontierResearch/SingleUniform.lean) now yields the required closed completeness including all divergent targets.

## Controls and limits

[Eleven controls](../results/single-one.txt) use actual closed K,U projections with d>r. The [checker](2026-12-14-single-one.py) inserts no rule for a projection. It evaluates the shifts, projections, removal of the prefix, delayed exchange and composition including both nested operands. These are checks on concrete instances. The [formal criterion](../formal/FrontierResearch/SingleOneCriterion.lean) has no finite word or multiplicity bound.

For 1≤d≤r, is the required projection automatic after the three checks? Neither criterion bounds the search for it. The general [Q004](../research/questions/Q004.md) remains **open**.
