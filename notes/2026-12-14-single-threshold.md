# A uniform net arity test for every last-repeat rule

Fix K and a proper ternary U t b x with t and b each occurring once. The number of x occurrences is unrestricted. Use [closed β](../research/problem.md). Write [d]x for K nested d times around x. Program equations in the proof are β conversions. A **trace** uses only whole head contractions.

## Result

Apply the [shape and retraction theorem](2026-12-14-single-tail.md). All bases have the form

    A P₁ … Pₘ (B Q₁ … Qₙ x) R₁ … Rᵣ

where A,B are t,b in either order, m+r ≥ 1 and the P,Q,R are nonempty binary trees on x. With r = 0 every such rule works. For r ≥ 1 use the following three tests.

1. If A = t, require m > 0.
2. Require at least one occurrence whose depth parity differs from that of its slot in U t b x. In the body t and x would be aligned at odd depth, b at even depth. Count every edge.
3. Require a closed K,U tree p and a trace

       p F X … X  →*  F s₁ … sₖ

   with N copies of X and N−k > r. The names F and X are distinct and inert. There is no condition on the residual operands sᵢ.

**These conditions together are necessary and sufficient.** Equivalently, after the first two tests, failure of completeness is exactly the universal inequality N ≤ k+r on all such paths. Exceeding the threshold once implies arbitrarily large gains. This gives a uniform exclusion target. The existence of a violating trace is **open** in general. No bound on p, N or path length is known here.

[SingleThreshold.last, trace and bounded](../formal/FrontierResearch/SingleThreshold.lean) are the Lean statements. [SingleCriterion](../formal/FrontierResearch/SingleCriterion.lean) already tests for a bare F after precisely r+1 inputs. [SinglePath.odd](../formal/FrontierResearch/SinglePath.lean) proves necessity of the parity condition. The work below shows why **any** gain greater than r is sufficient after these structural checks.

## Depth periods

Let D be the set of depths d at which some closed tree E_d acts by E_d x = [d]x under a binder. K supplies 1. A chain of unary operations f₁,…,fⱼ with receiver V abbreviates W(f₁,W(f₂,…W(fⱼ,V)…)), using

    W(a,b) = U ([n]a) ([m]b)    if A = b
           = U ([m]b) ([n]a)    if A = t.

Writing S[z] for substitution of z at every leaf of a block S, we have

    W(a,b) z = b (a z) R₁[z] … Rᵣ[z].

A chain supplies V with fⱼ(…(f₁ z)…) and jr further operands. Their contents are immaterial when accounting only for their number. In particular, the chain can place any expression with one occurrence of z at its rightmost leaf into V, paying r more operands per edge on that path.

By [amplification](2026-12-14-single-gain.md), test 3 gives some d > r in D. Conversely a wrapper above r gives a closed projection of depth 2d−r by W(E_d,E_d), with a lambda exposed before application. Thus these two hypotheses are equivalent.

A period c of D means that i+c belongs to D exactly when i does, for every i ≥ 0. Combining depths p,q by W gives p+q−r whenever nonnegative. The depth d > r gives a fixed positive increase. Every fixed decrease c valid whenever possible is then a period. Indeed with increase u, raise by u exactly c times and then lower by c exactly u−1 times to realize an increase of c. Zero is automatic. Periods add, multiply by natural numbers, and subtract whenever the result is nonnegative. The operation W(E_p,K) gives period r−1. If V z gives z with k operands, W(E_p,V) gives period k+r. See [SingleGrade](../formal/FrontierResearch/SingleGrade.lean).

We show that **two is a period**. This supplies every positive odd depth. If any of the exhibited periods is odd, subtract a multiple of two to obtain period one. All depths then occur and W(K,E_{2r}) supplies the required exposed depth r+1.

## Two occurrences of a payload

Suppose a closed V z exposes a nonleaf S[z] with a fixed number of operands. Let t′(y) contain y once at its rightmost leaf. Suppose t′(y) z gives z with L operands, the first a selectable closed A′, and the jth equal to y with a fixed number of operands, where 2 ≤ j < L. Keep L, j, this number and the right path length independent of A′.

Supply T = t′(y) to V by a chain. In S[T] follow the first operand of the head at each stage. At a block x B₁ … Bₚ, if B₁ is a nonleaf, this moves to B₁[T] with L+p−1 more operands. Otherwise one reaches T T directly with p−1 more operands. Thus there is a fixed surplus beyond T T. Expanding T T twice exposes A′ with 2L−1 operands before that surplus. The first L come from T A′ and the last L−1 are the remaining operands from T T. The selectable positions j and L+j−1 both carry the payload.

Use A′ = [s−1]K separately at each position s. Each selects its payload and erases an existing successor. The two resulting programs expose y with counts differing by L−1, even though the operands themselves can change. Hence L−1 is a period. [SingleDouble](../formal/FrontierResearch/SingleDouble.lean) counts j−2 positions between the first and selected operands, and L−j−1 after the erased successor.

### Outer b

The operation W(E_d,U K) subtracts m+2r. Thus m+2 is a period. This suffices at m = 0. Otherwise V = U K K exposes P₁[z] with m+r−1 further operands. If P₁ is a leaf this gives the consecutive decrease m+2r−1.

If P₁ is a nonleaf, let F_a be a chain of m copies of K ending at U ([n+1]a). The chain gives U ([n+1]a) ([m]z) with mr operands. One activates U. After the m leading operands drop, z receives a and r+mr−1 more operands. Take T = W(F_{A′},U y). On z the first tail operand activates U to put the m leading operands on F_{A′} z, followed by y with n+1 operands, then r tail operands and the other r−1 from W. Thus with s = r(m+1) we have L = s+m+2r, j = s+m+1. The only y lies at the rightmost leaf.

The difference between the period (r−1)(m+3)+2(m+2) and L−1 is two. See [SingleOuterB](../formal/FrontierResearch/SingleOuterB.lean).

### Outer t

Here m ≥ 1. Let ℓ(S) be the number of operands of the head of S. In particular S[[ℓ(S)]a] = a. Applying W(K,W(E_d,U)) to z supplies U ([d+1]z) with 2r operands. This subtracts m+3r−2 from d. W(E_d,U ([m]K)) subtracts n+2r−1 because K selects the inner child, leaving both lists of r−1 tail operands. So m+1 and n+1 are periods. At m = 1 or n = 0 these give period two immediately.

For 1 ≤ i ≤ m, the operator U ([i−1]K) K exposes Pᵢ[z] with m+r−i remaining operands after erasing its successor. Thus ℓ(Pᵢ)+m+2r−i is a period. If m ≥ 2 and P₂ is a leaf this gives period m, so again period one. Otherwise use P₂ for the nonleaf in the double occurrence argument.

Let d = ℓ(Pₘ), e = ℓ(P₁), C(a) = [ℓ(Q₁)]a. Use a chain of d copies of K ending at

    U ([m−1](U ([m]K))) ([n+1]C(a)).

Call this F_a. The receiver on z supplies U ([m]K) with Pₘ[z], C(a), and r more operands. This in turn supplies Pₘ[z] with Q₁[C(a)] … Qₙ[C(a)], C(a), r−1 further operands and the first r operands still pending. The chain pads z by d and adds rd operands. Hence F_a z gives z with first operand a and k = n+2r−1+rd more. This calculation also works for m = 1.

Now take

    H_y = U K ([n]y)
    T = W(U ([m]H_y), F_{C(A′)}).

Applying T to z supplies C(A′) to U ([m]H_y) z, giving H_y v where v = z Q₁[C(A′)] … Qₙ[C(A′)] C(A′). There are r+k+r pending operands. Both applications of C are needed. In H_y v the leading K selects P₁[v], erases P₂[v], and leaves the other m−2 leading operands, y v and the r tail operands. The first operand of v gives A′. Thus j = n+m+e and L = j+3r+k. The y in H_y lies on the all-right path inside T.

The previous periods imply that d+2 and e are periods, by using i = m and i = 1. Subtracting

    (r−1)(5+d) + 2(n+1) + (m+1) + e

from L−1 gives period d. Its difference from d+2 finishes the proof. See [SingleOuterT](../formal/FrontierResearch/SingleOuterT.lean), [SingleTFill](../formal/FrontierResearch/SingleTFill.lean) and [SingleTMark](../formal/FrontierResearch/SingleTMark.lean).

## Exchange at odd depths

We may now assume all exhibited periods are even, including r−1. In particular E_{3r} exists. Write

    G(a,b,c) = W(c,W(b,W(a,E_{3r}))).

Then G(a,b,c) z = a (b (c z)), since exactly 3r operands are discarded. This composes any odd number of operations. In each order construct a term L(a) with L(a) x = x a, where the single occurrence of the parameter a in the literal program has even depth.

### Outer b

Here m is even. Compose m copies of K then U ([n]a) to get S(a) x = W(a,x). W(U,S(K ([m]K))) x supplies U x ([m]K) with 2r−1 operands. This exposes x with n+3r−2, so the resulting period n+4r−2 forces n even. Likewise W(E_d,U K ([m+1]K)) lowers by ℓ(R₁)+2r−2, forcing ℓ(R₁) even. The extra operands from W include the required successor of R₁ even when r = 1.

Compose n copies of K then U to obtain F x = U ([n]x). Put

    T_a(c) = W(S(K a), S(K c))
    L(a) = W(F,T_{[m]E_{5r−2}}([ℓ(R₁)]a)).

Expansion gives T_a(c) v = v a R₁[c] with 3r−2 further operands. Thus L(a) x gives U ([n]x) ([m]E_{5r−2}) a with 4r−2 more operands. The activated E_{5r−2} receives x a and r further operands before those 4r−2, giving x a.

The first parameter of W lies at even depth and its second at odd depth. These parities give even, odd, even for the three parameters of G. The parameter of S(K c) is at even depth because n is even, and composing the K operations in pairs preserves this. The extra pad of ℓ(R₁) and the two second positions in W preserve even depth for a in L(a). See [SingleBSwap](../formal/FrontierResearch/SingleBSwap.lean).

### Outer t

Here m and n are odd, d = ℓ(Pₘ) is even and ℓ(Q₁) is odd. The last fact follows because U ([m]K) K selects Q₁ with n+r−2 more operands, giving period ℓ(Q₁)+n+2r−2. Use F_a from the outer-t calculation. Its k is even. Let q = k+r(n+2), which is odd. Let L(a) be the chain of n copies of K followed by U ([m]E_q) with receiver F_a. It supplies W(x,E_q) to F_a with r(n+1) more operands. This gives E_q (x a) with precisely r+k+r(n+1) further operands. Thus L(a) x = x a.

The two positions in W again have parities even, odd because the two odd pads compensate for the reversed order. The parameter in the initial receiver of F_a has depth n+2+ℓ(Q₁). Its chain of length d and the subsequent n+1 stages each preserve even parity overall. See [SingleTSwap](../formal/FrontierResearch/SingleTSwap.lean).

## Recover identity from a mismatched occurrence

The remaining steps concern **literal contexts** with exactly one distinguished occurrence. Only their actions use conversion. At odd depth we can abstract the hole. At even depth we can abstract after placing any fixed operator outside. To see this, follow the path. A right edge uses the sibling as operator, a left edge uses L of that sibling. Compose the resulting odd number of operators by G. The Lean proof works directly by induction on [the context](../formal/FrontierResearch/SingleLink.lean). See [SingleBindOdd](../formal/FrontierResearch/SingleBindOdd.lean).

First construct a closed pair operation P z a h = h z a K. We want P z a to give G(L(K),L(a),L(z)) = W(L(z),B(a)), with C = W(L(K),E_{3r}) and B(a) = W(L(a),C). Factor the latter term as J(z) (u V(a)) using this table.

| Order | J(z) | u | V(a) |
| --- | --- | --- | --- |
| Outer b, m > 0 | U ([n]L(z)) | K | [m−1]B(a) |
| Outer b, m = 0 | U ([n]L(z)) | L(C) | U ([n]L(a)) |
| Outer t | L([n]L(z)) | U | [m]B(a) |

Both holes have odd depth. Abstract V to get v, then abstract z in G(J(z),u,v) to obtain P. This uses the even first parameter position of G. See [SinglePair3](../formal/FrontierResearch/SinglePair3.lean).

Use D(a,b) = K (P a b). The list K,E₃,K reads a and K,K K reads b. Start M₀ = K and form M_{j+1} by abstracting z in G(Mⱼ,K,P z). Thus M_{j+1} z a = Mⱼ D(z,a). Reading the payload from Mⱼ y takes an odd number of fixed operands. At zero supply K. At a successor supply K, read D(y,K) recursively, then use the left projection. See [SingleDecode](../formal/FrontierResearch/SingleDecode.lean).

Choose a mismatched occurrence. Place M_N y at its input slot of U and M_N K at both others, taking N at least the maximum subtree head arity. Lean uses the leaf count. Each subtree has a value given by the resulting substitution and a payload. At a leaf the payload is its marker parameter. At a fork it is D of the left payload and the whole right value. The value equals a marker applied to its payload, with capacity decreased by the subtree head arity. This follows by induction using the marker equation.

From the full value first read the payload, then follow the chosen path. A left edge uses three operands. A right edge uses two, then an odd number to read the child marker. Thus the number appended has parity one plus the path length. Meanwhile the single y in the literal input program is at depth one greater than the depth of its input slot. The two extra units cancel modulo two. Because the chosen position is mismatched, the resulting context has odd depth. Its action returns y. Abstract it to obtain I. See [SingleParityRead](../formal/FrontierResearch/SingleParityRead.lean).

Finally W(I,E_{2r+1}) gives [r+1]x on x. Both in this case and in the period-one case, the outer call is an actual U with two arguments already supplied. It exposes a lambda, so conversion under the remaining binder gives a closed representative. [SingleThreshold.finish](../formal/FrontierResearch/SingleThreshold.lean) concludes by the closed projection criterion, with no η inference.

## Checks and next question

Run `python3.12 -B notes/2026-12-14-single-threshold.py`. The [direct reducer](2026-12-14-single-threshold.py) uses literal K,U programs in 300 tests of the two payload positions. The 144 shift configurations, 117 exchange checks and 15 full decoder paths in the [output](../results/single-threshold.txt) supply odd wrappers explicitly. These conditional tests do not establish that those wrappers exist. The general statements come from Lean.

Can one decide the uniform inequality on traces after the order and parity filters? A first target is U t b x = b (t x) ((x x) x), where r = 1 and a single gain of two would suffice.
