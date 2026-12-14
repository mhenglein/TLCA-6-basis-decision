# Changing the returned term at each use

Under [closed β](../research/problem.md) the following ternary rule forms a basis with K. This is an ordinary proof outside the Lean replay.

    Q[x]=(x x)(x(x x)),       U a b x → b (a Q[x] x) x.

Use [q]v for q copies of K nested round v. Write w(f)=U(K f),
W(f,g)=w(f) g, so W(f,g) z→g(f z)z. Put

    H=W(K,U),       G=U K K,       A(c)=W(w(K c),w(K K)).

Thus H v→W(v,v), G v→Q[v] and A(c) v→v c K v. All operators here
are pure K,U trees. The states and the trigger below are
expressions with displayed parameters, never assumed to be pure unary
operators by abstraction.

## The target table

Choose C an appender with p programmed prefix slots as in
[the prefix proof](2026-12-14-single-inner.md), of total width 2p−1. Let t=W(C,U y). On v the term
t supplies k=2p+1 arguments to v. Number them from zero. At indices
0,…,p−1 we set pure values V₀,…,V_(p−1). The last two entries are

    y Q[v] v,       v.

Set N=11. Define S₀=t and S_(b+1)=W(S_b,S_b). Their widths are
k_b=(k+1)2^b−1. Indeed S_(b+1) v→S_b(S_b v) v. Writing L_b(v) for
the actual argument list at v, by congruence one may take

    L_(b+1)(v)=L_b(v) ++ L_b(S_b v) ++ [v].

In particular for a<b, L_b(v) has L_a(v) as prefix, followed by a
fresh copy of all p programmed slots. No assumption about y is used.

The table below will give the following actions for arbitrary y,
with 0≤q≤N and q≤b≤N where applicable.

    t H             → K
    t ([q]K)        → [q+1]K
    t ([q]S_b)      → [q+1]S_b    if q<b
    t ([q]S_q)      → [q−1]H      if q≥1
    t t             → H t

For y=[2](U h), set M=U (U h) U. We additionally arrange

    t U             → M
    t ([q]M)        → [q+1]M.

## Why these actions suffice

Whenever a+q≤N, induction on a gives S_a([q]K)→[q+1]K, and
S_a H→K, using S_(a+1) H→S_a(S_a H) H. For the special y the
same induction gives S_a([q]M)→[q+1]M and S_a U→M.

Similarly for a+q≤b≤N,

    S_a ([q]S_b) → [q+1]S_b     if a+q<b
                 → [q−1]H       if a+q=b and q>0
                 → H S_b        if a=b and q=0.

In the induction step to a+1, the first S_a on [q]S_b has the strict
inequality and returns [q+1]S_b. The second S_a uses q+1, followed
by one argument [q]S_b. This gives each asserted boundary exactly.
Thus for a<N, putting b=a+1 gives

    Q[S_a] → S_b (K S_b)
           → S_a (S_a(K S_b)) (K S_b)
           → S_a H (K S_b) → [2]S_b.

Here S_a S_a→H S_a→S_b and S_a S_b→K S_b. The state changes at
every use, so an equation Q[t]=[2]t is unnecessary.

Let P₀=W(U,W(w(C),G)). This gives P₀ x→S₁(x), writing the payload
in parentheses. Indeed G t→[2]S₁ and the two arguments U x,x are
discarded. To change P to a program on one more stage f put

    next(f,P)=W(f,W(P,G)).

If P x→S_a(Y(x)) then next(f,P) x→S_(a+1)(Y(f x)), by the same two
erasures, now on f x,x. Starting with P₀ take the ten stages in
construction order K,K,U,K,K,K,K,K,K,K. This gives P with

    P x→S₁₁([2](U ([7]x))).

Now D=W(P,A(U)). With v=P x and h=[7]x, it follows that

    D x → v U K v x → M K v x
        → (U h) Q[K] K Q[v] v x
        → Q[K] (h Q[K] K) K Q[v] v x
        → h Q[K] K Q[v] v x → [2]x.

The final W has two real arguments of U. Therefore this gives a
closed β projection by exposing its last binder as in SingleInside.projection_closed.
Apply [SingleCriterion.criterion](../formal/FrontierResearch/SingleCriterion.lean) with SingleTail.Form.mk true [] [Q] dot [].
Here rest.length+2=2 exactly and allowed holds by swap=true. The first
variable a occurs at even depth four, hence also fails the parity
alignment test as required. No η is used.

## Realizing the table

Choose n₀,…,n_(N+2) as below. Set V_q to a width-seven appender
starting with [n_q+13]K, for 0≤q≤N+2. For example start at
A([n_q+13]K) and twice replace that term B by W(B,w(K K)).
The width seven avoids the index collision at q=8 of width three. Then V_q V_j→[n_q]K for any programmed
pair, and Q[V_q]→[n_q−1]K. These equations involve only pure terms.
Each dispatch below is a K tower. Erasing d entries at position j
leaves K to select j+d and discard its immediate successor.

In the following rows i denotes the zero-based slot in the original
k-argument output of t that is selected by K, with the next slot
discarded. The term in that slot sees exactly k−i−2 more arguments.

    input           i                    V_i
    H               n₀−6                 [k−i−2]K
    [q]K            n_q+q+3              [k−i−2+q+1]K
    U               n₂−14                 [k−i−4]U
    [q]M            n_q+q−11              [k−i−3]K

Indeed H V₀ V₁→V₀(V₀ V₁)V₁, where V₀(V₀ V₁)→[n₀−7]K.
On [q]K one gets V_q V_(q+2) on the tail beginning at q+3.
On U one gets V₁ (V₀ Q[V₂] V₂) V₂ and the remaining tail. The
first argument of V₁ gives [n₂−9]K, so V₁ yields [n₂−16]K
before V₂, as required. The last two slots now yield U (U h) U.

Finally M V_q V_(q+1)→V_q B V_(q+1) with

    B=(U h) Q[V_q] V_q Q[V_(q+1)] V_(q+1)
     → Q[V_q] (h Q[V_q] V_q) V_q Q[V_(q+1)] V_(q+1)
     → [n_q−5]K.

Thus V_q B→[n_q−12]K. The selector starts at q+1 and after selecting
slot i the final K acts on the original [q]M, giving [q+1]M.

For the remaining inputs [q]S_b, first erase q slots. S_b V_q
supplies L_b(V_q) to V_q, followed by the original positions q+1
through k−1. The combined length is k_b+k−q−1. The initial V_q V₀
gives [n_q]K, so K first selects index j_q=n_q+1 of this combined
list, then discards its partner. For each q choose offsets s_(q,a)
for a=q,…,N. The consecutive tests are at absolute indices

    i_(q,a) = k_a + s_(q,a).

At test a, if b>a one reads slot V_s of the next prefix (s=s_(q,a)).
If b=a one instead reads V_(q+1+s) from the tail. To jump from j_q
or a continuation test j to the next absolute test i, prescribe
[i−j−2]K at the corresponding slot V_(j_q) or V_s. At the successful
test a=b prescribe the following slot V_(q+1+s).

    [k−s−4]H        if b=q,
    [k−q−s−4]K      if b>q.

Indeed there are k−q−s−3 arguments after this tested slot and its
discarded neighbor. At q=b=0 this puts H on t. At q=b>0 this leaves
[q−1]H. At q<b it puts K on the original [q]S_b. The continuation
slot at a=N can be left unspecified.

All indices can be made disjoint. One generous choice is n_q=30+30q,
followed by disjoint pairs s_(q,a),s_(q,a)+q+1 starting at 500, each
next pair above the previous one, in lexicographic order on q,a.
Take p above every index and K in unused slots. The first program
used p=942. A separate count recovered 46,505,848 leaves.

## A shorter program and its check

The [checker](2026-12-14-single-shift.py) uses

    n₀,…,n₁₃ = 30,31,36,33,35,44,45,47,50,52,57,59,30,30.

Choose each of the first twelve as the least integer from 30 for
which all requested positions in that row and n_q+1 avoid 0,…,13
and all earlier choices. Choose the least s from 74 with s,s+q+1
both unused at each test in the same order as above. This gives
p=236, k=473, k₁₁=970,751. The distances between consecutive tests
exceed two since the successive widths differ by at least k+1 and
all offsets are below p. Every storage exponent is nonnegative.

Run `python3.12 -B notes/2026-12-14-single-shift.py` with assertions
enabled. The [log](../results/single-shift.txt) records 104 base
actions at Y=[2](U ([7]X)), X inert. They cover all 78 pairs q≤b
and the four other cases H, U and the two families K and M.
At q=b=0 the check includes H t → S₁. The composed certificate
for D X → [2]X uses 11,688,973 primitive leaves in D and
13,920,637,757 grouped contractions, counting every shared use.

The special path for C Z first reaches the neutral Z with 471
operands in 706 head steps. Checking the 236 programmed prefix
entries brings this to 1,178 steps. Each reuse substitutes for Z.
An assertion prevents inspecting any other slot. Other base actions
use literal heads with compressed K towers and reduction inside
applications when reading back an answer. The full certificate uses
transitivity, application congruence with checked endpoints, K and U
steps, and the base paths. Its count measures this congruence proof.
It makes no claim about normal-order cost. It checks only the required
instantiation of y. The limits are 600,000 nodes and a periodic check
of 15 million iterations and 25 CPU seconds.

During development, naive substitution into the whole prefix
exceeded Python's recursion depth. Checking the prefix before reuse
avoided this. A superfluous argument in an auxiliary check caused
an endpoint assertion and was removed. The [general positive test](2026-12-14-single-shift-test.md)
uses the same mechanism and still leaves cases undecided.
