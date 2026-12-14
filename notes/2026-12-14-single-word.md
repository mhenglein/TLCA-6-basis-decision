# Reading a necessary condition off the path to the single final parameter

Fix K and the ternary rule

    U a b z → b P₁(a) … Pₘ(a) ρₐ(z) a T₂(a) … Tᵣ(a).

Here m ≥ 0, r ≥ 1 and each P or T is a nonempty application tree on a. The first operand after ρ is exactly a. The word for ρ starts with L. Read from z outwards, applying L(v) = a v or D(v) = v a. For example LLD gives (a (a z)) a. Give each L weight +1 and each D weight −1.

**Theorem.** Under [closed untyped β](../research/problem.md), completeness implies every prefix has nonnegative weight and the whole word has strictly positive weight d. Two cases force the stronger inequality d > r.

* The word ends in D and P₁ = P₂ = a.
* All Pᵢ are a and the word ends in DD followed by any number of blocks D or LD. The list of Pᵢ may be empty.

In particular LD always fails. LLD fails with two initial bare copies even though it has strictly positive weight. The all-L classification in [C060](../research/claims/C060.md) illustrates why the ending matters. [C062](2026-12-14-single-return.md) strengthens both ending cases to unconditional exclusions by testing closed exchange.

## Following a name to the head

Use grouped K and U head steps on applicative terms with two inert names X,F. Call a term or stack old if it contains no X. A **hit** reaches X with any residual operands. A **bare hit** reaches X with none. Closed completeness would represent λx y z.x, so some old p must give a bare hit on p X F F. This uses the conversion-to-head theorem in [SingleVisible.need](../formal/FrontierResearch/SingleVisible.lean). In particular the two occurrences of F can be identical. It uses neither η nor cancellation of applications.

Two facts keep inductions on the number of steps strict after a U step.

1. If a term built by applying old terms and copies of q gives a hit, q itself gives a hit on some old stack in no more steps. This also holds separately for bare hits. Follow the calculation while all copies are stored. Once q is at the head, split X occurrences into those in that copy and those in its stack. Replace each set in turn by F. Both runs follow the same steps, and one retains the final head X. If the head copy supplies it, the erased stack is old. Otherwise erase the head copy and take another step outside the remaining stored copies. This is induction on the successful length, including the zero step case. See [SingleSeen](../formal/FrontierResearch/SingleSeen.lean) and [SingleExtract](../formal/FrontierResearch/SingleExtract.lean).
2. If old c applied to q and an old stack gives a hit, replacing q by X gives a hit in no more steps. Indeed run with X until it is exposed. Substitution of q for X preserves every preceding step. A partial primitive or a different inert head would remain so after substitution. If q is β-convertible to X and the original hit was bare, the replacement gives a bare hit by conversion-to-head and determinism. See [SingleFreeze](../formal/FrontierResearch/SingleFreeze.lean) and [SingleBare](../formal/FrontierResearch/SingleBare.lean).

## A failed prefix or total zero

Suppose some prefix goes negative or the total is zero. Call this a bad word. It starts LD or contains DD, since otherwise every D matches a distinct immediately preceding L and the first L is spare.

First, ρ_U(X) cannot give a bare hit on an old stack. At an initial LD the block U X U is partial or gives U supplied with the rule's list for first input X. Its second operand is X-headed. If U fires it leaves that head applied. If DD occurs, take the prefix through that pair. The head U has at least three internal operands. When m+r ≥ 2 every call supplies at least three more internal operands on the new head, all built from U and X. No outside operand can intervene and an X head stays applied. At m=0, r=1 use the two-input calculation below. In all cases extraction propagates the obstruction out through the rest of the word.

Now let old p give a bare hit on p X with an old stack e. We claim p reduces to K or U, or e is empty. Induct on the number of steps. An internal step on p reduces the measure. An old inert head cannot help. K a erases X and U a X is partial or gives X applied. For p = U a b put c = b P₁(a) … Pₘ(a). One step leaves

    c ρₐ(X) a T₂(a) … Tᵣ(a) e.

Extract bare hits for a X and for ρₐ(X). Apply induction to a. If a reduces to U use the preceding obstruction, with conversion-to-head on the successful stack. If a X reaches X without extra operands, substitution gives a v →* v for every v, and a D leaves X applied. If a reduces to K, each L adds one K layer and D removes one. Attempting D at zero layers strands an argument on X permanently. Thus success for a bad word requires total zero and ρₐ(X) is convertible to X.

Freeze that operand as X. Induction on c rules out the empty stack case since a follows X. If c reduces to K then the whole stack after X has length one and e is empty. If c reduces to U it needs another operand y after X and a. This supplies a with the list for first input X and last input y. The K action of a selects the first entry. When m=0 that entry is already an application with head X. When m>0 the list has length ≥3, leaving at least one operand on X. This proves the claim. Neither K nor U gives a bare hit on X F F, proving the first exclusion.

## Positive weight at most r

Say p is good if p z y w reaches z with at least one operand for arbitrary z,y,w. With n ≥ 2 operands after z this leaves at least n−1. For a good a, ρₐ(z) on r+1 or more operands reaches z applied when the prefixes are nonnegative and d ≤ r. Traverse the word backwards. D supplies an operand and L loses at most one. At every remaining prefix of weight h at least h+1 operands are available. Just before each L this is at least two.

Suppose also that a reducing to U has the same conclusion for ρₐ(z). Then any old p giving a hit on p X with some old stack is good or reduces to U. Induct as above, this time allowing residual operands. K and U a are good. In the case U a b, extract a hit for a X and freeze ρₐ(X) to get one for c X. Both are shorter. If c is good, evaluation on z y w leaves ρₐ(z) with at least r+1 operands. If c reduces to U, put R = ρₐ(z). The next head is a with the supplied list for first argument R and an additional r operands. Both first slots are R-headed. Good a selects the first, leaving at least r+1 operands after flattening its head spine, since for m=0 the first is already applied. Otherwise a reduces to U and selects the second, supplying at least r+1 operands. Either way the word calculation gives z applied. This proves goodness for U a b. It excludes a bare hit on p X F F by determinism, since U itself exposes F. The general transfer is [SingleStation](../formal/FrontierResearch/SingleStation.lean) and [SingleNetwork](../formal/FrontierResearch/SingleNetwork.lean).

For P₁ = P₂ = a, assume a →* U. For each prefix term t prove simultaneously that t t t reaches z applied and t a does so on any two or more further operands. Begin with t = z for the first property. An L takes t to a t. The term (a t) (a t) (a t) goes to (a t) t t … then to t t t … . Likewise (a t) a x … goes to a t t … then to t t t … . D uses the second property at the previous prefix to establish both. This proves the required conclusion for any ending D, including LLD.

## Two inputs when there are fewer leading copies

Here m = 0 or 1, the leading slot if present is bare, a →* U and the word contains D. Fix z. Call B strong if B y w reaches z with at least two operands for arbitrary y,w. Then B with any fixed operands is also strong, as is ρ_B(v), since it begins with head B. Call B preserving if B v is strong for every strong v. Then ρ_B(v) is strong for such v by induction on the word. In fact for preserving B it suffices that B v be strong.

Build templates from a strong seed (initially z) by B ↦ a B and B ↦ V(B) = a B a. Let S(B) be the list B T₂(B) … Tᵣ(B). Whenever a reaches the head we may reduce it to U.

### No leading slot

Prove for every template B that it is preserving and that ρ_B(a), ρ_B(a C) are strong for all C. Both assertions hold at the seed.

For A = a B, the step A v y w →* v ρ_B(y) S(B) w gives preservation. Until the first D the word is Lʲ, j ≥ 1. Including that D gives

    Aʲ v A →* v H S(B) … S(B),     H = (ρ_B)ʲ(a B),

with j copies of S(B). The induction hypotheses make H strong. When v = a C, the prefix a C H B exposes H with at least two operands. When v = a, the term a H B is strong since a H B y w reaches B ρ_H(y) S(H) w and B ρ_H(y) is strong by preservation. Extra arguments and the rest of the word preserve the result.

For A = V(B), if H = ρ_B(v) is strong then A v →* a H S(B) is strong by that same calculation. Apply this with v strong, v = a and v = a C. This proves preservation and the two tests, extending from A v through the remaining letters.

### One leading slot

Now a B v y w reaches v B ρ_B(y) S(B) w. Also V(B) v reaches ρ_B(v) supplied with B, ρ_B(B), S(B) and the tail of S(B). Both operations again preserve the preserving property. In particular V(B) v is strong whenever ρ_B(v) is strong.

Write W(B) for any sequence of the template operations starting at B, including the empty sequence. For every template B the term B W(B) is strong. Induct on the construction of B. The seed case is immediate. For V(C), use C W(B) strong by induction and the V calculation. For B = a C, it suffices to prove W(B) C strong. Induct on W. The empty case uses C C strong. For W(B) = V(E), use E C strong by the inner induction. For W(B) = a E use C E strong by the outer induction, since E is built on C.

Next ρ_B(a) is strong. Induct again. At V(C) use the V calculation and ρ_C(a) strong. At B = a C use the first D as before. The expression Bʲ a B reaches a C ρ_C(v) S(C) with possible surplus, where v is B for j=1 and C for j>1. Indeed each outer call on a further operand passes C to the next iteration. The previous paragraph gives C v strong. This makes ρ_C(v) strong and the call on a exposes it with at least two operands. Preservation handles the remaining letters.

### Restarting at a double D

In both cases the extra D at V(B) a gives a strong term by the test on ρ_B(a). Thus a double D after any prefix gives a new strong seed. Formally, for each prefix term p prove that p and p a are templates (possibly with different seeds) and p a a is strong. The L step uses the two operations and the test just proved. The D step restarts from the strong term. Extra D and LD preserve strength, the latter by the calculation for V(B) with B strong. This proves the second positive-weight obstruction.

At m=0, r=1 this also supplies the earlier bare-hit argument. After the first DD the block U B U U reduces to U ρ_B(U) B, a partial primitive. With one more operand a bare hit would remain an X head with exactly one operand after an additional input, contradicting strength by determinism. With at least two further operands strength already forbids it. Use z = X and a = U here.

## Limits and controls

[SingleWordTest](../formal/FrontierResearch/SingleWordTest.lean) collects the Lean statements. [Direct evaluation](2026-12-14-single-word.py) checks cancellation through length 12 and probes the two separate induction conclusions on bounded programs. Runs reaching the limit are UNKNOWN. For LLD with m=r=1, or LDL with m=0,1,2 and r=1, take bare lists and p = U U ([m]K), where [m] adds m K layers. Then p X K F F reaches head X but p X F F reaches head F. This p is already partial with two inputs to U. It refutes the stronger auxiliary dichotomy outside its hypotheses. These [controls](../results/single-word.txt) do not imply completeness. The positive-weight cases outside the [stronger exclusions](2026-12-14-single-return.md) remain **open** here.
