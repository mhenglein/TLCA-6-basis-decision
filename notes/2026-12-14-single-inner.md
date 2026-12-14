# How a block's position affects completeness

Use K and

    U a b z → b (a Q₁[z] … Qₙ[z] z) z

with an arbitrary finite list of trees Qᵢ on z. This note uses **one-based block positions**. Define square chains and right combs by

    C₀ = B₀ = z,     C_(h+1) = (z z) C_h,     B_(h+1) = z B_h.

**Theorem.** If each Qᵢ is either C_(hᵢ) or B_(hᵢ), the pair is a basis under [closed β](../research/problem.md) exactly when

    some i has hᵢ ≥ n−i+2.

Thus the empty list fails. A single chain needs exactly two or more links, improving the sufficient bound of seven in [C051](../research/claims/C051.md). A single right comb needs the same number. With two positions C₂,z fails while z,C₂ works. Any one adequate block suffices even if the other trees are arbitrary. See [SingleInnerDecision.lists, inside and comb](../formal/FrontierResearch/SingleInnerDecision.lean).

## Upper and lower tests for arbitrary trees

For a block Q let δ(Q) be the maximum of right steps minus left steps on a root-to-leaf path. Equivalently

    δ(z)=0,    δ(P Q)=max(δ(P)−1,δ(Q)+1).

If all δ(Qᵢ)≤n−i+1 then the [offset obstruction](../formal/FrontierResearch/SinglePath.lean) excludes completeness. Indeed the entry offsets of a,b,z in U a b z are −1,0,1. In the body the offsets of a and b are −n−1 and −2. Each of the two bare z's outside the list has offset one. The root of Qᵢ has offset i−n. No occurrence exceeds its allowed offset. [SingleInnerPath.necessary](../formal/FrontierResearch/SingleInnerPath.lean) allows n=0 as well.

In the other direction compute two numbers for Q.

1. Start with rank zero at z. At P Q, if the rank of P is positive subtract one from it. Otherwise add one to the rank of Q.
2. Use wt(z)=2 and wt(z D₁ … Dᵢ)=2+i+wt(D₁) for i≥1. Decompose the right branch into factors S₁ (S₂ (… (S_H z)…)). Return the height H if all the Sⱼ are nonleaf and have the same weight. Return zero otherwise.

Let score be the larger number. **If some score(Qᵢ)≥n−i+2 the pair is a basis.** For C_h the height equals δ=h. For B_h the rank equals δ=h. This proves the theorem once sufficiency is established. More generally, agreement of the two threshold tests decides the answer. [SingleInnerDecision.test](../formal/FrontierResearch/SingleInnerDecision.lean) gives a verdict when either direction applies. A missing verdict leaves the input undecided by this test.

## The common construction

Write [j]x for j iterations of K around x. Put w(f)=U ([n]f) and W(f,g)=w(f) g. Cancellation gives W(f,g) z =β g (f z) z. Pick a closed tree C and a number k satisfying

    C z v =β z E₀ … E_(k−1) v

for all z,v, with the k operands allowed to depend on the inputs. **The extra v matters.** For instance C=w(K A) satisfies this equation with k=1 and E₀=A. We never infer C z =β z A by cancelling v.

Let T(y)=W(C,U y). By [the raw and padded calls](../formal/FrontierResearch/SingleInnerBase.lean),

    T(y) z =β z E₀ … E_(k−1) (y Q₁[z] … Qₙ[z] z) z.

Suppose Qᵢ[T(y)] =β [H]T(y) for all y with fixed H≥n−i+2. Set d=H−(n−i)≥2. The receiver G=U ([i−1]K) K satisfies

    G z =β ([i−1]K) Q₁[z] … Qₙ[z] z.

It selects Qᵢ[z], discards the next argument and leaves n−i arguments. This counts the last z when i<n and discards it when i=n. Hence G T(y) =β [d]T(y).

As in [C076](2026-12-14-single-reuse.md), let E(j,p) mean j iterations of W(K,·) around p. It feeds p with [j]x and j more operands. Put

    P_(d−2)   = E(d−2,W(U,W(w(C),G))),
    P_(j+d−1) = E(d−1,W(Pⱼ,G)).

Each Pⱼ x gives T([j]x). On the initial call G receives T([d−2]x) with exactly 2+(d−2) more operands. On reuse it receives Pⱼ ([d−1]x) with 1+(d−1) more operands. All d are absorbed in each case. See [SingleInnerSave](../formal/FrontierResearch/SingleInnerSave.lean).

Choose j≥n+4. W(Pⱼ,w([k+1]K)) on x gives T([j]x) s x for s=[k]K. It skips the k operands supplied by C and selects the penultimate operand, discarding s. Thus [j]x receives the list Q₁[s],…,Qₙ[s],s,x, leaving depth j−n−2≥2. The count r of trailing blocks in [C056](../research/claims/C056.md) is one. The order is permitted. The decoder is an actual U with two operands. [SingleInnerDecode](../formal/FrontierResearch/SingleInnerDecode.lean) uses C056 with the parity check supplied by the selected Qᵢ. The bare final z itself has the same parity as its input slot. No η step is used.

## Equal weights

Choose C=w(K A) with A=[wt(S₁)]K. Thus t=T(y) sends its input to the head with A followed by two more operands. For any nonleaf S the term S[t] gives A with wt(S) operands. Indeed S=z D₁ … Dᵢ sends D₁[t] to the head with A and 2+i−1 further operands. By induction, D₁[t] A itself gives A with wt(D₁)+1 operands. At a leaf D₁ use the three-slot equation directly. This proves the claim, so every Sⱼ[t] gives K. The whole chain returns [H]t.

For the first two factors, the leaf obtained by following the first operand recursively has depth congruent to the factor weight modulo two. The two factors start at opposite depth parities. Hence Qᵢ has both leaf parities and passes the independent test. [SingleInnerChain](../formal/FrontierResearch/SingleInnerChain.lean) also proves that the height calculation recognizes precisely the stated positive chains.

## Rank

Choose p≥2 larger than the rank of every subtree of the selected block. The Lean witness takes the number of leaves plus two. Program the first p slots of C with any old terms V₀,…,V_(p−1), at total width k=2p−1. For p=2 take W(w(K V₀),w(K V₁)). On z this gives z V₀ V₁ z. Given the shorter program C′ for V₁,…,V_(p−1), take W(w(K V₀),C′). The first supplied slot V₁ gives w(K V₀) z V₁ =β z V₀ V₁ and a final z is added. Thus each increase adds two to the width. This is [SingleInnerPrefix](../formal/FrontierResearch/SingleInnerPrefix.lean).

Put L=k+2 and Vⱼ=[2L−j−2]K. For t=T(y) and j<p we have

    t ([j]t) =β [j+1]t.

Indeed [j]t skips j slots. Then t receives Vⱼ, another L−j−2 operands, and finally the original [j]t. On Vⱼ it gives Vⱼ with L operands, leaving [L−j−2]K. The next L−j−2 operands expose K and the very last slot gives K ([j]t). See [SingleInnerRelay](../formal/FrontierResearch/SingleInnerRelay.lean).

Thus every subtree Q gives Q[t] =β [rank(Q)]t. At a positive left rank the right child is discarded. At zero left rank apply the last equation to its rank on the right. Uniform leaf parity would force rank zero for even depths and one for odd depths, by simultaneous induction. A rank of at least two therefore supplies both parities, proving sufficiency. See [SingleInnerRank](../formal/FrontierResearch/SingleInnerRank.lean).

## Checks and limitations

After building SingleInnerDecision run `python3.12 notes/2026-12-14-single-inner.py`. [The independent checker](2026-12-14-single-inner.py) traverses actual paths for the upper test and compares all three possible answers with Lean. Across all [6,918 lists](../results/single-inner.txt) through nine total leaves, including the empty list, the counts are 1,901 positive, 2,982 negative and 2,035 undecided. A second comparison used 22,620 coded lists of length one to four, with either constructor at heights zero to five. These allow repeated encodings of the same tree. The exact height condition agreed on all of them.

For 23 programs the checker uses grouped K,U head contractions. It caches completed head computations and charges their full step counts on every use. Each program is run with repeated inert fillers and no surplus, then with distinct fillers and a surplus sentinel. No program hit the 350,000-node or 2⁶⁰-step limit. At C₂ the depth-two witness takes 179,698 steps. At B₂ the formal table size is five, yielding a 183-leaf witness. A smaller table of size two also passed on this example. It suffices here because the only right-child ranks requested when the left rank is zero are zero and one. The general Lean program uses the larger size.

**Open beyond the exact class.** At Q=(z z) (z z) the path maximum is two, rank is zero and the height test fails. Neither direction above decides this single block. Can an obstruction account for multiple visits to the same subtree?
