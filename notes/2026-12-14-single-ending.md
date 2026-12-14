# The last run of D before a final L

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Closed β convention](../research/problem.md)

Take K and a single rule

    U a b x → b {a}ᵐ ρₐ(x) {a}ʳ.

Braces are separate arguments. Here m ≥ 0 and r ≥ 1. Start at x and read a nonempty word from inside out, beginning with L. The letters act by L(v) = a v and D(v) = v a. Write J and D for the letter counts, and d = J−D. Call the word balanced if **every prefix** has nonnegative balance, allowing zero. A projection of depth h is the closed term λx.[h]x with [h]x denoting K iterated h times on x. Representability means conversion to the actual term by β alone, including under binders.

[Earlier results](2026-12-14-single-word.md) exclude negative prefixes or a nonpositive total. For m ≥ 2, words without D work by [C060](../research/claims/C060.md), and words ending in D fail by [C062](../research/claims/C062.md). Consider words having a D and ending in L.

* **One D in the last D-run.** For m ≥ 2 the pair fails, even for arbitrarily large d. It cannot express closed exchange or open composition.
* **Two or more D's in that run.** For m ≥ 2 and a balanced word with d > 0, the pair works exactly when it has a probe of sufficiently large net gain, defined below. In particular it works for d > r.

Thus with m=2, r=1, the word LLLDL fails but LLLDDL works. Both weights exceed r. With the same first two slots the body changes from b a a (a ((a (a (a x))) a)) a to b a a (a (((a (a (a x))) a) a)) a. All the proof statements apply to untyped programs. A positive conclusion covers every closed target, including those without normal forms.

## Why a single D obstructs exchange

Use the grouped K,U head steps of [SingleTrace](../formal/FrontierResearch/SingleTrace.lean) with two inert names F and X. Write bare F for **exactly** F. A hit means reaching head F with any number of operands. Call a term late if it hits after some finite number of extra X arguments. A large term reaches X with two or more operands. Both properties survive a head step and arbitrary further applications. For late terms, the [selective replacement proof](../formal/FrontierResearch/SingleHead.lean) permits replacing an inert X by any term, or any subterm by one that hits. Each copied occurrence follows its original replacement. In particular, if a y and v both hit, then a v hits.

[SingleValid](../formal/FrontierResearch/SingleValid.lean) uses the following least predicate.

1. All atoms are valid.
2. Late and large terms are valid.
3. If p and q are valid, p q is valid provided that whenever q reaches bare F, p reaches neither bare X nor bare U.

Every F-free term is valid by structural induction, since head steps preserve that absence. At X q only clause 3 is possible, giving valid q which cannot reach bare F. At U a neither exception in clause 2 applies. Indeed U a is partial and U a X X reduces to an X-headed term. Thus validity of U a implies valid a which cannot reach bare F.

We prove preservation by grouped steps. An internal step of p preserves the side condition at p q, by prepending that step. The K contraction uses the stored operand directly or the stability of the exception. At U a b z any exceptional introduction on the whole or on U a b is stable. Otherwise we have valid a,b,z and a cannot reach bare F.

For such a the whole middle ρₐ(z) is valid. If a reaches neither X nor U, use clause 3 at every letter. If it reaches X, any D gives a large term, as every word starts at a with at least one argument. Each final L is valid since the preceding result cannot reach bare F, and it too has head X.

Suppose a reaches U. A pending term is valid or has the form aⁱ v with i ≥ 1 and v reaching bare F. Here the power denotes unary iteration. Each L preserves this alternative. Every D restores validity. For the exceptional aⁱ v use [SingleLastD.both](../formal/FrontierResearch/SingleLastD.lean) on two further X's. The two leading copies in each U call ensure that (aⁱ v) a X X reaches v with a list of operands. It therefore hits, giving the late alternative. Crucially, the **last** D immediately follows an L, so the result of that D reaches a partial U with two arguments. It cannot reach bare F. Each following L is then valid and reaches a partial U with one argument. This proves the middle claim in [SingleSolitary](../formal/FrontierResearch/SingleSolitary.lean).

Write R = ρₐ(z) = a y and t = b {a}ᵐ. We need validity of t R a. The [pair argument](../formal/FrontierResearch/SinglePairing.lean) uses clause 3 twice unless R reaches bare F and t reaches X or U. At X the pair is large. At U supply an extra X. The result begins a R since the leading list is nonempty. It hits by selective replacement in a y. Thus t R a is late. Any further a's preserve validity by clause 3. The Lean proof uses double negation for preservation, sufficient to rule out a finite path to a contradiction. It requires no decision procedure for head termination.

If p represented λx y.y x, applying it to F and X would give a path from p F X to X q, then a path from q to bare F by unary and bare readback. The closed p cannot reach X or U, the latter because U F X is partial. Thus p F X is valid, a contradiction. For open composition replace both older variables by X and take fresh input F. This gives an F-free p and paths from p F to X q, from q to X v and from v to bare F. A path from p to U would stop at U F, and one to X would force q = F. Thus p F is valid. Inversion twice contradicts the last path. Closed exchange and open composition have each been excluded separately.

The distinction at DD is essential. With LLLDDL, m=2, r=1, a=U and z=[13]F, the prefix through DD gives bare F. The final L stores it under U. Supplying [3]X and K then gives X with this bare payload. At m=0 or 1 the step on (U (U F)) U with two X's can already land at X instead of hitting F. These failures delimit the proof.

## Turning net gain into depth

A probe consists of a closed K,U tree p with p F {X}ⁿ reaching head F with l residual operands. Allow those operands to be arbitrary, including active copies. The strict test is

    J(n−l) > D+r.

For **any** m and balanced word with d > 0, this test is equivalent to unbounded representable projection depths by [SingleWordDepth.criterion](../formal/FrontierResearch/SingleWordDepth.lean). The necessary direction takes a sufficiently deep closed projection. For the converse, [C054](../research/claims/C054.md) gives an operator a which, applied to arbitrary x with n further arguments, gives x with l arguments. The same works with any additional surplus. Let g=n−l, a positive number. With l+Jg−D extra operands, ρₐ(x) gives x with l operands. Read the letters backwards. An L consumes g net and a D adds one. Immediately before each L the available count is at least l+g because each earlier prefix has nonnegative weighted balance. All these equations allow conversions between applications.

Set W(a,b)=U a ([m]b), so W(a,b) x gives b ρₐ(x) {a}ʳ. Wrapping an action from N to l with W(a,−) gives one from N+G to l, for G=Jg−D−r > 0. Start the original action on rn operands, with residual L₀=l+(r−1)n. Apply the gain step rj times, giving consumption r(n+jG) to L₀. Now wrap in W(K,−) exactly i=n+jG times. Since ρ_K(x)=[d]x by prefix balance, this supplies [di]x with ri operands and leaves [di−L₀]x whenever di ≥ L₀. Vary j to obtain unbounded depths. The outermost W exposes a lambda before x is supplied. [SinglePump.represent](../formal/FrontierResearch/SinglePump.lean) uses this fact to get the actual closed projection. For d > r the primitive K already supplies the required probe.

## What changes when the final D-run contains DD

Assume m ≥ 2 and w ends in DD followed by k ≥ 1 copies of L. Suppose also that w is balanced, d > 0 and projections are unbounded. Put M=m+r. An appender of length n sends arbitrary x to x with n further operands. Those operands may depend on x. We use three direct counts.

1. For V=U p, the term ρ_V(x) with one further argument gives x with JM+D+1 arguments. Every L consumes one and produces M+1. Each D adds one. The first two final slots are p,p by the innermost L. The last is p by the outermost L and r ≥ 1. The two assertions have separate [proofs](../formal/FrontierResearch/SingleWordLoad.lean).
2. Write ρ_U(x) = Uᵏ σ(x), where σ ends at the last D. Then σ appends t arguments **without** a trigger. For a block (Uʲ v) U with at least one further operand, two steps expose h=U^(j−1) v with h,h first. One U had a single stored argument and the other none, giving a total gain of 2(M−1) measured from the external stack. If h=U y, the prefix h h h gives y with y,y first, gaining 2(M−1) again. Each further D adds one. The last extra D supplies the trigger, and all earlier blocks have an operand. Thus t=2(J−k)(M−1)+D−B where B counts D-runs. [SingleWordStock.appends](../formal/FrontierResearch/SingleWordStock.lean) proves existence of a uniform t by induction, which is all the formal construction needs.
3. Supply Uᵏ v with P,P. For P=Uᵏ U, each layer with P=U p fires two steps to expose the next layer with p,p first. The total gain is 2k(M−1). With P=U, the first pair consumes one extra operand. Thereafter the next layer has two copies of itself first. The gain is 2k(M−1)−1.

The seed W(U K,U K) appends JM+D+M+r operands. For any appender A of length n, take

    W(U,W(U P,A)).

On x the receiver A gets ρ_(U P)(ρ_U(x)) and 2r more operands. There are n+2r ≥ 2 triggers available. Apply counts 1, 3 and 2 in that order. The resulting lengths are n+T and n+T−1 with T=JM+2J(M−1)+2D+2r−B. Both shifts are positive. A sufficiently deep available projection E_h sends x to [h]x and gives ρ_(E_h)(x) = [Jh−D]x by prefix balance. So W(E_h,A) shifts lengths down by Jh−D−r whenever possible. Each positive upward shift together with that fixed positive downward shift makes the upward shift a period by [SingleShift.both](../formal/FrontierResearch/SingleShift.lean). Consecutive periods imply period one. Thus every length occurs.

For an arbitrary target depth b choose an available h large enough that Jh−D ≥ r+b, and take A of length Jh−D−r−b. Now W(E_h,A) supplies depth b, again with an exposed binder. This proves [all projection depths](../formal/FrontierResearch/SingleWordShift.lean).

## The two open tests

The [chain](../formal/FrontierResearch/SingleWordChain.lean) C(n,h,b) is n nested W calls with coefficients E_h then n−1 identities, and receiver b. For n,h ≥ 1 and Jh ≥ nD, it supplies b with [Jh−nD]x followed by nr further operands. The first word supplies [Jh−D]x. Each identity word appends D operands, which the padding erases.

For arbitrary delay l ≥ 0 set

    L_l(f) = C(J−1,M+D,W(U f,E_(Jr+l−1))).

This sends x and l more arbitrary inputs to x f. Indeed the chain supplies [JM+D]x and the last projection leaves a single trigger. Count 1 gives the result. Write C_h(b)=C(J,h,b), delivering [J(h−D)]x with Jr further arguments. The selector equation U z ([M]p) y =β p z uses the last copy of z after M erasures.

The following recursions describe [the peeling construction](../formal/FrontierResearch/SingleWordPeel.lean). For i from k−1 down to 0, P_(i,l)(p) sends x and l more arguments to p (Uⁱ σ(x)).

    P_(k−1,l)(p) = W(U,L_(l+r−1)([M]p))
    P_(i−1,l)(p) = C_D(P_(i,l+Jr−1)(L_0([M]p)))     for i ≥ 1

Each application of delayed exchange leaves one argument for the selector. Put P(p)=P_(0,0)(p), and iterate this operation on its parameter. Then

    Q_l(p) = C_(t+D)(P_(0,l+Jr)(P^(J−1)(p)))

sends x and l more arguments to p x. The J occurrences of σ each append t operands, consuming exactly the Jt layers of K. To retain one U take H(p)=P_(1,0)(p) when k ≥ 2, or H(p)=W(U,Q_r(p)) when k=1. Either gives p (U σ(x)) on x. Thus

    G(p) = C_(t+D)(P_(0,Jr)(P^(J−2)(H(p))))

gives p (U x) by the same J cancellations. Here J ≥ 2. Finally put

    a = L_0([M]Q_(J+D−2)(g)).

In ρₐ(U x) every L appends the selector and every D appends a. The first two of the J+D operands give Q_(J+D−2)(g) x, which discards the rest. Hence G(W(a,Q_r(f))) sends x to f(g x). Together with L_0 this supplies the two open tests of [C047](../research/claims/C047.md). [SingleWordOpen](../formal/FrontierResearch/SingleWordOpen.lean) checks both the older-name scopes and the conclusion for closed β.

## Evidence and limits

The [control script](2026-12-14-single-ending.py) instantiates the literal body at each step. Its [results](../results/single-ending.txt) distinguish a miss at an intermediate unary head from a mismatch at the payload. The 471 bounded timeouts are UNKNOWN. For positive examples with q=d−r > 0 the script chooses q−1 upward shifts, using the longer shift on exactly enough occasions to make the new length plus the desired depth divisible by q. Repeated W(K,−) then gives that depth. This is a finite construction for the tested subfamily.

The probe equivalence alone supplies no bound on programs or traces. The next question is whether all balanced words ending in DD then L's with d > 0 and m ≥ 2 admit such a gain even for d ≤ r. The broader question [Q004](../research/questions/Q004.md) remains **open**.
