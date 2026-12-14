# Bases with the first argument repeated

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Setting and exclusions](2026-12-14-single.md) · [Lean theorem](../formal/FrontierResearch/SinglePair.lean)

**Theorem.** For all m ≥ 0 and J ≥ 2, K and the following proper rule form a basis for [closed untyped β](../research/problem.md).

    U t b x = b {t}ᵐ (tᴶ x) t

Braces denote m separate argument slots. A power is nested unary application, so t² x = t (t x). In particular K with λt b x.b (t (t x)) t works. The first binder occurs m+J+1 times, the second and last just once. Each primitive is individually simply typable. Assign x type α and t type α → α. Give b the m function domains followed by α, then another function domain and any result type. This typing observation is ordinary mathematics. Typing is never imposed on representatives or targets.

The order matters. With the parameter heading the body bound **first**, [SinglePrefix.blocked](../formal/FrontierResearch/SinglePrefix.lean) excludes the same pattern for all these counts. The theorem here has exactly one t after the iterated child. It leaves the general [single-repeat question](../research/questions/Q004.md) open.

## Outline

We construct identity. That supplies enough control over argument counts to give a tree L(a) for exchange, then a tree H(f,g) for composition. Finally U makes the two copies of x needed for S. All auxiliary equations below are β-conversions on the arguments shown, with arbitrary terms in the slots. The proof includes the step under the final lambda separately.

Write [d]a for K nested d times around a, so [0]a = a. Use the abbreviation

    V(a,b) = U a ([m]b)
    V(a,b) x → b (aᴶ x) a.

Only the full displayed application of V has the indicated action. In particular U as an argument still uses all m leading slots. A useful direct calculation is U y ([m+1]a) z → a y. See [SingleSeries](../formal/FrontierResearch/SingleSeries.lean).

## Counting arguments

An expression E adds e arguments if E x converts to x followed by e operands. The operands may depend on x. An expression D wraps to depth d if D x converts to [d]x. Set

    q = J−1,    M = Jm+1,    P = JM+1,    B(a) = V(U a,K).

The term B(a) y z reduces to (U a)ᴶ y z. This is y with J(m+1)+1 operands, the last a. Indeed each outer U a consumes one operand and produces m+2. Starting from a single operand z always leaves at least one to consume. The final a remains last since the next layer works on the first operand. [SingleLength.stack](../formal/FrontierResearch/SingleLength.lean) proves the count and separately retains this last a.

Consequently C = V(K,B(K)) adds M arguments, since it starts the preceding calculation with [J]x. If E adds e arguments, V(C,E) adds e+P, and V(K,E) adds e−q whenever e ≥ q. In the latter case [J]x discards J of the e+1 operands, leaving e−q.

These shifts make P and q periods of the available lengths on the nonnegative integers. To reverse a shift, first take enough upward steps and then the downward steps, using the common multiple Pq. Thus the gcd is a period by Euclid's algorithm. Since P ≡ m+2 modulo q, both q and m+2 are periods. When gcd(q,m+2) = 1, length M is available and 1 is a period. Hence length zero is available, giving identity. The rest of the proof also handles the other cases. See [SingleShift](../formal/FrontierResearch/SingleShift.lean), [SingleAppend](../formal/FrontierResearch/SingleAppend.lean) and [SinglePeriod](../formal/FrontierResearch/SinglePeriod.lean).

K wraps to depth 1. Replacing a wrapper D by V(K,D) increases its depth by q, giving every depth d = 1+lq. If E adds e operands, V(D,E) wraps to depth Jd−e−1 provided that number is nonnegative. In particular we can wrap to depth s as soon as s+M is a period. Take d large enough that e = Jd−s−1 ≥ 0. Then e+s is divisible by q. Starting with the available length M, add e+s and subtract s+M to obtain e. No coprimality assumption enters this argument.

## Identity for m positive

Write Hᵢ = Uⁱ x for i nested applications, with H₀ = x. Starting from a selector a₀ chosen below, set

    aᵢ₊₁ = [m+1](U aᵢ)
    I = V(U,U a_{J−1}).

On x this becomes U a_{J−1} H_J U. For i positive and any z, U aᵢ H_{i+1} z becomes H_{i+1} followed by m+2 operands. The first operand is aᵢ. On it and the next operand the head reduces to U a_{i−1} Hᵢ by the direct calculation above. Exactly m operands remain. Use the first as the next z and retain the other m−1 as surplus.

At i = 0 we reach H₁ a₀ w with m more operands from this layer, plus the accumulated surplus. This gives

    a₀ {x}ᵐ (xᴶ w) x

followed by m+(J−1)(m−1) = J(m−1)+1 operands. Their values are immaterial.

* For m = 1 choose a₀ = [2]K. This leaves K x, which discards the one remaining operand.
* For m ≥ 2 put s = J(m−1)+4. Since s+M = (J−1)(2m−1)+2(m+2), the preceding period calculation gives a wrapper D to depth s. Choose a₀ = [m−2]D. This leaves D x applied to x, then xᴶ w, then x. The remaining depth s−3 is exactly the surplus.

This proves I x =β x. [SingleUnwind](../formal/FrontierResearch/SingleUnwind.lean) tracks these operands without reducing them.

## Identity for m zero

Even J is already covered by the coprime case. For J = 2i+3 use two trees with particularly short actions.

    L(a)   = U K (U (U a) K)            L(a) z   → z a
    T(a,c) = U K (U (U a) (U c))        T(a,c) z → z a c K

Indeed (U a)ᴶ ([J]z) w reduces to z a for any w by the count above. Write Hᵢ as before and put

    D₀     = T(K,[J−1]K)
    Dₖ₊₁   = T(K (L(K Dₖ)),K)
    I      = U U (L(K Dᵢ)).

For any p and z, H_{r+1} (K p) z reduces to p Hᵣ. Applying this twice shows D_{k+1} H_{r+2} → Dₖ Hᵣ. At the bottom D₀ H₂ becomes H₂ K ([J−1]K) K, then (U x)ᴶ ([J−1]K) K. With m = 0 the resulting list has J+1 arguments and its last two are x, by expanding once and using the last-operand calculation on the remaining J−1 layers. The result is K x x → x. Finally I x → H_J (K Dᵢ) U → Dᵢ H_{J−1} → x. See [SinglePair](../formal/FrontierResearch/SinglePair.lean).

## From identity to composition

From I, which adds zero operands, V(I,E) adds one more than E. This gives all lengths and hence all wrapper depths. Take D of depth m+1. Now L(a) = V(D,B(a)) gives L(a) x =β x a, since [J(m+1)]x discards every operand except the last a.

Set F(a) = L([m+1]a). The direct calculation gives F(a) (U y) z =β a y. The following trees act by G_d(a) x =β a (Uᵈ x).

    G_{J−1}(a) = V(U,F(a))
    G_{d−1}(a) = V(I,G_d(F(a)))       for d > 1.

The first equation uses Uᴶ x as the input to F(a) and U as its next argument. In the second, Iᴶ x converts to x and the spare operand I lets F(a) remove one layer of U. This reaches G₁ since J ≥ 2.

Now Q(a) = G₁(F(a)) gives Q(a) x y =β a x. Consequently V(b,Q(f)) x =β f (bᴶ x). To undo this iteration, let A be g wrapped in J−2 applications of the transformation Q, and put R = F(A). Then R (R (U x)) converts to A x. Each further application of R supplies a single operand to the result, removing one Q. Altogether Rᴶ (U x) =β g x. Thus

    H(f,g) = G₁(V(R,Q(f)))       H(f,g) x =β f (g x).

For J = 2 the number of Q removals is zero. See [SinglePeel](../formal/FrontierResearch/SinglePeel.lean) and [SingleCompose](../formal/FrontierResearch/SingleCompose.lean).

## Closing the construction

The slot f occurs once in H(f,g). We can abstract a single occurrence of a variable y in an application tree. Use I for y, use H(p,A) for p (A y), and H(L(p),A) for (A y) p when p is fixed. This only asserts how each result acts on an operand.

First abstract y in H(f y,H(g,L(K))) to obtain b. Thus b y z =β f y (g (z K)). Next abstract x in V(K x,b) K to obtain w. Its action is

    w x =β b x (K x) =β f x (g x).

Finally H(w,I) has this action and exposes an actual lambda because the outer constructor is U supplied to two arguments. [SingleWire.close_under](../formal/FrontierResearch/SingleWire.lean) opens that lambda under weakening, uses the action on the fresh variable there, and closes by congruence. This establishes conversion to λx.f x (g x) for arbitrary earlier trees, as required by [RankOpen.enough](../formal/FrontierResearch/RankOpen.lean). No step cancels application on a fresh variable. [SinglePair.complete](../formal/FrontierResearch/SinglePair.lean) concludes completeness, including for targets without normal forms.

## Checks and limits

The [direct checker](2026-12-14-single-series.py) constructs the four applied witnesses and contracts whole rules with a list of pending arguments. Its [eleven controls](../results/single-series.txt) include m = 0, m = 1, J = 2, both parities and a common divisor of three. For its final wrapper of depth m+1 it starts at the least positive congruent depth d modulo q. For d = 1 use K. Otherwise V(K,E) with E adding q−d operands gives depth d. Repeat the depth increase by q. This shortens the explicit trees. Run `python3.12 -B notes/2026-12-14-single-series.py`. The counts measure one implementation. The quantified conclusion comes from Lean.

The shift test alone missed positives, including m = 0 and J = 3. Neither failure of that test nor high contraction counts imply an exclusion. The [extension to arbitrary trailing lists](2026-12-14-single-project.md) answers the next question for J greater than the trailing count. At or below it the projection was open at this stage. [C060](../research/claims/C060.md) now gives the full decision.
