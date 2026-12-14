# A decision with no leading copy and at least two trailing copies

For K and U a b x → b ρₐ(x) {a}ʳ with r≥2, build ρ from x by a word starting with L, read outwards. Each L replaces v by a v and each D replaces v by v a. The final r operands are separate literal copies of a.

## C074

Under [closed β](../research/problem.md) the pair forms a basis exactly under these four conditions.

1. Every prefix has at least as many L's as D's, and the whole word has more L's.
2. The word does not end in DD.
3. Delete the prefix through the last DD, or nothing if there is no DD. The remainder does not start LD.
4. At r=2 only, exclude a word starting LLD, ending L and containing no DD.

The first three conditions already give every closed first-input projection λx y₁ … yᵢ.x, including identity. In particular **every word excluded at step 4 has all these projections** but fails closed exchange λf x.x f and open composition. For example LLDL works at r=3 and fails at r=2. LLD works at both counts. LLDDL has a DD and passes with r=2.

[SingleZeroDecision.decision](../formal/FrontierResearch/SingleZeroDecision.lean) takes the physical trailing count minus two. The same file proves the projection statement and the separation. No necessity of the three checks for projections alone is asserted.

## What remains to prove after C073

Write J,D for the letter counts, d=J−D and C=Jr+D. The four negative tests and the reduction to a projection follow from [C073](2026-12-14-single-blank.md). For the positive part assume only steps 1–3. The all-L case is [C060](../research/claims/C060.md). With D>0 we construct for arbitrarily large n an actual closed K,U program taking x and n arbitrary further arguments to x with l operands for a fixed l. Thus J(n−l)>D+r eventually. [SingleWordDepth.deepen](../formal/FrontierResearch/SingleWordDepth.lean) and the adjacent shifts of C073 give all depths via an exposed last binder. For completeness use the fourth check and C073. Finally, for any word excluded at step 4, removing the last L leaves a word built from LLD by appending L and LD. Induction gives the first three checks. Apply [C072](2026-12-14-single-hits.md) to obtain the two failures.

The next sections construct the program. All positions start at **zero**. A list following its head is applied from left to right. Write [i]p for i nested K applications and write a stage a for x ↦ ρₐ(x). Nesting U a b around a receiver b passes this transformed input to b followed by r copies of a. A list of stages leaves its control groups in reverse order.

## Cancelling and prescribing operands

Use C073's notation. At U the deleted prefix acts as σ(x) giving x on t operands. The suffix v starts A and uses A=L, B=LD, acting by A(z)=U z and B(h)=U h U. Write λ=1 at a terminal L and 2 at terminal LD, f(p)=[λ]p. For a layer sequence acting on its argument, q denotes the increment on a nonempty list after the input. At A it is r. At B above increment q the new width is

    j = Jq+D+λ+q+2r−2.

Recall the two consecutive positive increments from C073. For n>0 use d−1 stage pairs, choosing the number of larger increments so n plus their sum is a multiple cd of d. Prepend c stages K. The resulting Corr(n) consumes n arbitrary slots and returns the input, preserving all surplus. Use no stages for n=0. The controls of Corr are K,U or U p. In particular, at terminal LD use Corr(C−1),U p to append just p. Call this operation Put(p).

A fixed appender L has L z = z S for some fixed list S. We can require a prescribed prefix of any finite length and choose the total length h **before** filling in the prefix. Start with U (U K) (U K), of width C+2r. At terminal LD the stage U p with receiver L puts C slots ending p before S. Prepend Corr(C−1) to retain p followed by S and the fixed controls. At terminal L keep a dummy in front, use it as the trigger, and keep a new dummy and p by the same cut. Remove the last dummy with Corr(1). See [SingleZeroPrescribe](../formal/FrontierResearch/SingleZeroPrescribe.lean).

## A state that absorbs all the inner controls

The inner stages will transform an input Y to F. Require F z to give z on N slots, starting with the entire list of L. Require position u to contain a marker Z=α(σ(Y)), where α is a possibly empty layer sequence. Take h≤u and u+2≤N. The other entries may depend on z. Set

    G=U F F,    W₀=JN+D,    H=W₀+N+r,    ℓ=W₀+u.

Then G z gives z on a list E of length H. The first W₀ slots come from ρ_F(z), starting with the prescribed prefix. Another N slots come from applying F to that term. Thus the same prefix appears again at W₀. Position ℓ contains Z and the final two entries are F,F. In particular ℓ+4≤H. [SingleZeroResponse](../formal/FrontierResearch/SingleZeroResponse.lean) proves just these facts without assuming F is a fixed appender.

To obtain G, follow F's construction by Corr(t),U with receiver U f(p), where p is C073's selector for v ending in [r−1]U. The cancellation gives v(F). The receiver and the r controls U supply p with 2r−1 more slots. The peeling ends at U F ([r−1]U) z = U F F. Every unused control is either an inner stage, f(p′) for an earlier selector, or an actual Q from a B at r=2. For Q the action on the first argument agrees with that of f(p′), which is sufficient in G Q. [SingleZeroPeel](../formal/FrontierResearch/SingleZeroPeel.lean) and [SingleZeroReturn](../formal/FrontierResearch/SingleZeroReturn.lean) use this applied equality directly.

Every f(p′) has form [c]U or [c] (U z), with c≥r−1+λ or c≥r+λ respectively. Bound the number of K's in all the selectors p′ by b, before the outer padding f. Take a≥b+2r+10+n where n is a startup width chosen below. Request the first a+5 positions of L, giving h and then N,H. Fill them as follows.

    E₀=[a]K,     E_(a+2)=[H−a−6]U,
    E_j=[H+r−j−3]U for j=1 and all selector positions,
    E_i=[H−i−4]U for i=a+1−r, except in III.

For [c]U take j=c+1. For [c] (U z) take j=c. These positions are at most b+3. They start at 3 for final L or 4 for final LD. Repeated positions agree. Unspecified slots can be K.

On K the first slot E₀ selects E_(a+2) and erases its successor. On U the head E₁ receives H+r−2 slots. On either padded selector E_j receives H+r−j−1 slots. On U p the head E₀ receives H+r−1 slots and selects E_i. In each case the resulting U receives exactly F,F. Therefore every such control restores G. The separate initial stage g below is used for the exit.

## Producing F

Write Sᴸ for the list from reading the word with L as the coefficient, namely the fixed list of L at each letter L and the term L at each D. Its length is Jh+D. In I and IIa take n=0.

**I. Final L.** Let k≥1 be the number of terminal L's. Begin at Y with U as a stage. The result is U Z with α omitting the final A of v. Append Corr((J−k)r+D),U L. On one trigger z, the k outer L's supply k iterations of ρ_L on z followed by rk copies of L. The preceding D supplies its own trigger, so the correction erases everything contributed through that D. F z therefore gives z on

    k copies of Sᴸ,    ρ_Z(L),    r copies of Z,    rk−1 copies of L.

Take N=k(Jh+D)+r(k+1), u=k(Jh+D)+1. This works even if α is empty. See [SingleZeroRun](../formal/FrontierResearch/SingleZeroRun.lean) and [SingleZeroLeft](../formal/FrontierResearch/SingleZeroLeft.lean).

**Terminal LD.** Begin with U,Corr(t),U. This gives two copies of v applied to σ(Y), hence B(h₁) with at least two layers in h₁. We use F=U L m where m is h₁ or its predecessor, of increment q. Then F z gives m ρ_L(z) {L}ʳ. This gives z on Sᴸ followed by q+r slots. The second of these is the prefix before the last A in m applied to σ(Y). At m=U z′ it is z′. At each intervening B the innermost L in the expanded word preserves this entry, since there is at least one trigger. This is the [marker induction](../formal/FrontierResearch/SingleZeroMark.lean). Thus N=Jh+D+q+r, u=Jh+D+1.

**IIa. At least three trailing copies.** Use Put([j−1] (U L)), where j is the width of B(h₁). Its final slot is h₁, giving F with m=h₁.

**The two-copy startup.** For input y, write Q=ρ_(h₁)(y). Then B(h₁)y gives h₁ ρ_Q(h₁) Q Q. Choose y by Put so Q=F. Let n be the increment of h₁. The word ρ_F(h₁) supplies W₀ slots beginning with the prescribed list. Acting on that list, h₁ adds n slots, so E₀ selects original position j=a+1−n. In both cases E₀ receives W₀+2n+1 slots in total.

**IIb. The last layer of h₁ is B.** Then n>2. Take m=h₁ and y=[Jn+D−1] (U L). The final D of ρ_(h₁)(y) leaves h₁ last since h₁ needs no trigger. Thus Q=F. Program the extra slot E_j=[W₀+n−j−2]K. This slot is separate from i and all the selector positions. Both final F entries survive. The selection therefore gives K F F, hence F.

**III. The last layer of h₁ is A.** Then h₁=U m with m nonempty and n=2. Take y=[C−1] (U L). The last slot of ρ_(U m)(y) is m, so Q=F. Now the first F triggers h₁ and only the second F remains at the end. Also j=i. Program

    E_i=[W₀−i+1]K,    E₃=[N−5]U.

Position 3 is free at terminal LD. The startup leaves K F, so append Put(K) to get F. During an actual U p reset, there are instead the N entries of the final list and F,F after the W₀-list. The same skip at i erases the first three of those N entries. The K selects the fourth and erases the fifth. Thus E₃ gets N−5+2 entries ending F,F, giving G. This is the collision handled by [SingleZeroReset.twice](../formal/FrontierResearch/SingleZeroReset.lean). See [SingleZeroStart](../formal/FrontierResearch/SingleZeroStart.lean) and [SingleZeroRight](../formal/FrontierResearch/SingleZeroRight.lean) for both startups.

## Exit

Choose g as a fixed appender of width h′ programmed through slot a+1. Give its slot a the value [h′−a−2+ℓ−1]p. Then G g gives E₀ on g's list followed by E from position 1. The selection and skip put p at Z with H−ℓ−1 slots after Z.

* When α is empty take p=K. This gives Y on e=H−ℓ−2+t slots.
* Otherwise take p=U f(selector) with the selector of α ending in [r−1]K. The same peeling gives Y on e=H−ℓ−1+r+δ(α)−2+t slots, where δ is the sum of noninitial increases in C073.

Prepend g and c stages K to the program. Then Y=[cd]ρ_g(x). All controls ahead of the g group restore G. After its first g there remain r−1 more copies of g. Give cd+1−r−e additional arguments. Together these consume exactly the padding, leaving x on Jh′+D slots. Increasing c yields the claimed unbounded gain. [SingleZeroAction](../formal/FrontierResearch/SingleZeroAction.lean) chooses c after all the other lengths. The padding and skips use ordinary β reduction under application.

## Checks and scope

[The syntax comparison](2026-12-14-single-zero.py) checked every word of length 1 through 15 against the actual Lean Boolean at r=2,3,7. The [98,301 comparisons](../results/single-zero.txt) all agree. Among 32,767 words, 6,684 pass at r=2 and 7,060 at each larger count tested.

The [literal evaluator](2026-12-14-single-zero-literal.py) uses only grouped K and U contractions on application trees. The [ten rows](../results/single-zero.tsv) include every startup, the negative LLDL case at r=2, and inputs with nonempty deleted prefixes. The evaluator uses a tighter bound on actual padded selectors, fills unused positions with K, and chooses the K run just large enough for strict gain. These choices need not be those of Lean. Its individual reset checks use no cache. In receiver and complete runs, a redex U a a z can reuse the path for that exact redex on an empty suffix. The path lifts over any uninspected suffix. The table distinguishes executed and expanded contraction counts. Limits are per observation. Any cap yields UNKNOWN and supplies no exclusion.

From the checkout after building SingleZeroDecision, the commands to reproduce the controls are

```sh
python3.12 -B notes/2026-12-14-single-zero.py
python3.12 -B notes/2026-12-14-single-zero-literal.py LLDDL:2:full LLDL:2:full LLDDLL:2:full LLDDLLDL:2:full LLDL:3:full LLD:2:full LLLD:2:full LLDDLLD:2:full LLD:3:full LLDLD:2:full
```

The decision concerns a single path and literal operands. What happens at zero leading and one trailing copy, where a B needs a trigger and the initial repeated D-run can fail to supply it? Arbitrary trees in [Q004](../research/questions/Q004.md) remain **open**.
