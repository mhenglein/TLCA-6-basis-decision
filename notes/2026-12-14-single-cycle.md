# One leading copy and any positive trailing count

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Lean statement](../formal/FrontierResearch/SingleDualDecision.lean)

For K and the literal rule

    U a b x → b a ρₐ(x) {a}ʳ,      r ≥ 1,

with r separate copies, read the word defining ρ from x outwards.
It starts with L and uses L(v)=a v and D(v)=v a. J counts L's and D
counts D's. For the [closed pure β convention](../research/problem.md)
the pair is a basis exactly when all three checks pass.

1. Every prefix has nonnegative balance and the total d=J−D is positive.
2. The word does not end DD.
3. Delete everything through the last DD, or delete nothing if there
   is no DD. The remainder does not begin LD.

[SingleDualDecision.decision](../formal/FrontierResearch/SingleDualDecision.lean)
uses a formal argument r one less than the physical trailing count.
[The projection criterion](2026-12-14-single-one.md) gives necessity
and sufficiency when d>r. [The previous decision](2026-12-14-single-ld.md)
handles r≥2. At r=1 words without D are covered by the [power
classification](2026-12-14-single-direct.md). This leaves r=d=1 and D>0,
under all three checks.

The remaining construction will give arbitrarily large net gains.
For example, LLD and LLDDL both work. The first has no DD and the
second has a stripped prefix of balance zero. After stripping, split
the remainder into A=L and B′=LD, pairing each D with the preceding L.
The first piece is A by check 3. The balance is the number of A's,
at most one by check 1. Hence there is exactly one A. With δ indicating
a terminal D, the remainder is L if δ=0 and LLD(LD)^b with b≥0 if δ=1.

The proof builds a closed program with two states. Its input is kept
in both. Each ordinary control advances the state by D modulo two, so
the parity of the number of controls determines which state reaches
the exit. The same K padding that fixes the parity also absorbs the
cost of extraction. No bound on a witness search is assumed.

## Operations on an arbitrary input

Call a term old if it is built from K,U alone. Write C=2J+D, s=C+3, W(p,q)=U p (K q), H(p,q)=W(U p,U q).
For this value of r, W(a,b) x gives b ρₐ(x) a. Nesting W around a
receiver in list order therefore applies the operators’ ρ actions to the
input in order. The receiver sees this result followed by the controls
in reverse order. In the following operation calculations the controls
are set aside until the last section. As usual S_A is the list of a
fixed appender A, S_A^w replaces each L by S_A and D by A. H(p,q)
appends s entries, first p and last q. Arbitrarily prescribed old
prefixes of length n are available at total length s+n(C+1), by the
[C069 cuts](../formal/FrontierResearch/SingleRackPrescribe.lean)
with d=r=1. Concretely start with H(K,K), prepend each desired
entry v from right to left using W(U v,−) preceded by C−1 K stages.
At terminal D the C slots of ρ_(U v) end in v. At terminal L
the first slot of the previous list is a dummy, used as trigger.
The C+1 slots after triggering end in v and leave a new dummy just
before v after the cuts. Drop the last dummy by one further K stage
at terminal L. All padding [n]x denotes K^n x.

Fix a single old p, chosen below. First(x)=U x is a list of K,U,H(p,q)
stages for both endings. Apply t copies of K then U, t the number
of operands exposed after x by spelling the stripped prefix at U
(zero for the empty prefix, fixed by the [prefix lemma](../formal/FrontierResearch/SingleOneTail.lean)
otherwise). A K stage pads once by prefix balance and total one. At terminal L this suffices. At terminal
D remove the B′ layers outside U x from the outside in. A B′ appender
of length n ends in its previous layer. Supply [n−1]K and one arbitrary
more slot to keep that last entry. This is implemented by Js+D−2 copies
of K and H(p,[n−1]K), because the word ends LD and the last two
entries of ρ_H are [n−1]K,H. The layer lengths starting at s are
iterates of n↦Jn+D+3.

Even more useful, for any old f, Apply(f,x)=f x is a list of such
stages. First form U x. At terminal D use Js+D−2 copies of K and
H(p,[2]f). At terminal L append [2]f and K individually, each desired
entry a by Js+D−1 copies of K then H(p,a). In either case
U x ([2]f) z gives f x. This is an applied equation with no cancellation.

## Two states

Fix old appenders L,L',A of lengths h,h',a. Take V=U L, R=W(V,U).
For arbitrary payload X define

    Y=W(L',U X),   S_Y=S_(L')^w,X,ρ_X(L'),X,    n=Jh'+D+3.
    P=Jh+D,        Q=Jn+D,                       W₀=Q+a.

Here W₀ is a number, distinct from the W constructor. In particular
Y appends n slots. All equations below for Y hold at any X. We need

    ρ_L(L)=ρ_L(V)=[2]U,     L Y=A,     Y L=[2]U,
    v S_Y^w S_A=U            for v=L,V,[2]U.

Put Z_0,Z_1 as follows. The two columns have exactly the indicated
meanings, with z an arbitrary input.

    ending L                                        ending D
    Z_0=W(L,U Y)                                    Z_0=U Y L
    Z_1=U L (U Y)                                   Z_1=U Y
    Z_0 z=z S_L^w Y ρ_Y(L) Y                        Z_0 z=z S_Y^w S_A Y
    Z_1 z=z S_L^w S_Y^w S_A Y L                     Z_1 z y=z Y ρ_Y(y) Y

The defining equations imply Z_0 L=U Y and Z_1 L=U Y L for both
endings. For every pair c,v from {L,V,[2]U}, U Y c v equals U Y.
For c=[2]U use the last Y. For c=V use Y L=[2]U. For c=L use
U Y L v = v S_Y^w S_A Y, which holds on arbitrary v.

Write i′ for i+D modulo two. At a general step use an actual
operator Z representing i. At terminal L it must satisfy the displayed
list equation for Z_i on every input. At terminal D for i=0 it must
satisfy the list equation for Z_0, and for i=1 it must be convertible
to U Y. Thus Z L always gives the result just computed. We claim

    Z′=ρ_V(Z) represents i′,    G(Z)=U Z V,    R Z=G(Z′).

For ending L, ρ_V(Z) z gives Z L, then C−2 controls, then
ρ_L(z),L. Each control is L,V or [2]U since intermediate triggers
are only L or V. The last intermediate control is L as the outermost
L immediately follows D. Pair cancellation therefore leaves U Y or
U Y L according to i′. The final two operands give the required
list on z. This verifies the property of Z′ on every input, with no
use of η. For ending D the C slots of ρ_V(Z) begin and end L,
all of the same three kinds. After Z L the C−1 remaining controls
reduce in pairs. At parity i+D−1 even the result is U Y, representing
1. Otherwise it is U Y L, representing 0. This time the calculation
needs no input. See [the transition](../formal/FrontierResearch/SingleDualSwitch.lean).

For the state action use

    G(Z) z → Z L ρ_L(ρ_Z(z)) L Z = z B_i.

In either ending B_0 is the expansion of ρ_Z followed by
S_L^w,Y,ρ_Y(L),Y,Z. The list B_1 is the expansion of ρ_Z
followed by S_L^w,S_Y^w,S_A,Y,L,Z. Each expansion is S_Z^w
except at terminal D, i=1, where ρ_(U Y) appends C slots directly,
beginning Y,ρ_Y(v),Y with v=Y or U Y according to whether the word
starts LL or LD. No equality of operators is inferred from a
calculation on z. Let T_i=|B_i|. Thus

    ending L     T_0=(J+1)(P+3)+D+1,     T_1=(J+1)(P+W₀+2)+D+1
    ending D     T_0=J(W₀+1)+D+P+4,      T_1=C+P+W₀+3.

## Common layout

One-based positions L_i,M_i,A_i denote slots of L,L',A respectively.
Use b=60, q=20, j=30, z=b+s+10, k=C+P+z−3. Prescribe L through 70
and A through 55, obtaining h and a before k is calculated. Prescribe
L' through k+3. This fixes h' and all
remaining lengths. Unassigned slots may be K. The entire table is
noncircular. Build A first, then L, then R, then L'. Define

    p=[b+s−1]K,
    F_0(m)=[m−2]H([14]K,K),    F_1(m)=[m−3] (U ([11]K)).

The required common slots are

    L_1=U ([q−1]K),                  M_1=U ([j−1]K)
    L_2=M_2=[b−1]K,                  L_3=M_3=K
    L_(q−2)=L_q=[h+P−q+2]U,          M_(q−2)=[n+h−q]A
    L_(j−2)=[n+h−j+2]U,              L_j=[h+W₀−j]U
    M_12=[n−11]R,                    M_15=[n+s−17]R
    M_(b+3)=[W₀−n−b−5]U,             M_4=[v−1]K,     v=Q−n+48
    M_50=M_51=[W₀−v−3]U,              A_50=[a−51]U
    L_(q+3)=[b−q−5]K,                M_(j+3)=[b−j−5]K.

All indices are disjoint within each list. The large lengths easily
suffice, e.g. h≥70, a≥55, n≥2h', W₀≥2n+a, s≥8.

Here are the checks. A selector [i−1]K on m entries takes entry i
with m−i−1 left. For c=U ([i−1]K) on a list starting U p₀, two
U calls first give [i−1]K a list with two extra entries, the original
third and later entries now at their indices plus two.

* ρ_L(L) starts L_1 on S_L,S_L^w[2..]. By the two calls the selector
  at q picks L_(q−2) on h+P−q operands. At ρ_L(V), L_1 instead sees
  L,ρ_L(L_2),L,S_L^w[3..]. The next U call gives the selector on
  S_L followed by two new entries, L,S_L^w[3..]. It therefore picks
  L_q on the same h+P−q operands. Both give [2]U.
* L Y starts L_1 on S_Y,S_L[2..], again the two-call case. It picks
  M_(q−2) on n+h−q operands. Similarly Y L picks L_(j−2) on n+h−j.
  These give A and [2]U.
* V S_Y^w S_A uses the same calculation as ρ_L(V), now exposing
  M_1 on L,ρ_L(M_2),L and the old tail. The selector at j gets
  S_L first and h+W₀+1 entries in total, so L_j receives h+W₀−j.
* [2]U S_Y^w S_A puts M_4 on W₀−2 operands. The selector v takes
  entry v+2 of the original list, namely M_(50+δ) in the final S_Y.
  For L S_Y^w S_A first use L S_Y=Y L=[2]U. If the word starts LL,
  the very same selector now picks original position n+v+2=Q+50,
  namely A_50, on a−51 operands. If it starts LD then the next L
  follows that D by prefix balance. Thus [2]U starts with Y,S_Y.
  It exposes M_3=K on W₀−n−2 operands beginning M_2,ρ_(M_2)(M_4),M_2.
  This gives M_2 on W₀−n−4 operands, starting M_2,M_5,M_6,...,
  hence M_(b+3) with W₀−n−b−5 left. All give U.

The suffix of B_0 allows F_0(m) on m operands to return R Z.
It selects Y,Z, then H([14]K,K) on Y exposes [14]K on S_Y
and s−1 further entries, selecting M_15 with n+s−17 remaining.
Likewise F_1(m) uses Y,L,Z. Its U call gives Y ([11]K) with
three further operands ending Z, so [11]K on S_Y supplies [2]R
by M_12 and again gives R Z. This applies to any sufficiently
long suffix in the following steps.

## Three controls

Each control K,U,H(p,q′) for arbitrary q′ returns G(Z) to R Z and hence G(Z′).
In every case except terminal D on state 1, B_i begins with a full
S_L or S_Y and the controls all reduce to slot b on its suffix.

* For K write the leading slot U Q' where Q'=[m−1]K and m=q or j.
  This gives U Q' K on the rest. The K receives Q',a dummy,Q' then
  slots from 5 onwards. Thus Q' sees Q' and slots from 5, selecting
  slot m+3. Its padding selects b and erases b+1.
* U goes directly to slot 2 on three new operands and slots from 4
  onwards. Again it selects b, erasing b+1.
* H(p,q′) supplies the leading slot with its own s entries followed
  by the old tail. Its first entry p receives three replacements,
  its remaining s−2 entries, then the old tail. Position b+s is
  precisely initial slot b. Again b+1 is erased.

For ending L both states initially have S_L. Put

    L_b=[P+20−b−2]K,   L_16=L_17=F_0(T_0−P−21),    M_20=F_1(T_1−P−21).

Thus all controls select B_i[P+20], leaving T_i−P−21. At i=0
this is slot 16 or 17 of the second S_L^w, after the three extras
and possibly one D. At i=1 it is M_20. Hence the returns.

For ending D, i=0 starts S_Y. Put M_b=F_0(T_0−b−1). For i=1 put

    M_(b+s)=F_1(n+T_1−b−3),     M_(j−2)=[2n−j] ([k−1]K)
    M_z=F_1(T_1−C−P−z−1),       M_(k−1)=M_k=[Q−n−k−1]F_1(T_1)
    M_j=[n+Q−j]F_1(T_1).

These entries are disjoint since b+s≥68, z=b+s+10, k=C+P+z−3>z+1.
The slot M_(j−2) ensures Y Y=[k−1]K by the same two-call calculation
as L Y. Consequently ρ_Y(Y) selects M_(k−1) or M_k from the second
S_Y of S_Y^w, on Q−n−k−1 operands, yielding F_1(T_1). And ρ_Y(U Y)
selects M_j on n+Q−j operands by the same calculation as ρ_L(V),
again F_1(T_1).

Now B_1 begins Y,F_1(T_1),Y. Thus U gives F_1(T_1) on exactly T_1
slots ending Y,L,Z. The K gives Y Y with T_1−3 operands. The k-th
is B_1[C+P+z]=M_z, leaving T_1−C−P−z−1. Finally H(p,q′) gives Y
on S_H followed by B_1[2..], hence p on S_Y and s−1+T_1−1 more.
It picks M_(b+s) on n+T_1−b−3. This finishes the shared reset.

## Chain and exit

At state 1 put E=[n−3]K. For terminal L use g=H([T_1+s−3] (U E),K).
Then G(Z) g sends g's first entry T_1+s operands as in the ordinary
H reset. This leaves U E on Y,L,Z. Hence E receives S_Y followed by
three more slots. Selecting X and erasing its successor leaves 4.
For terminal D use g=H(E,K). Here G(Z) g gives E on S_Y and
s−1+T_1−1 more slots. Again selecting X leaves s+T_1−1.
Call these two costs e. In either case ρ_g(x) gives x on Js+D terms.

Starting at x take g then c copies of K, giving X=[c]ρ_g(x).
Construct Y=U L' (K (U X)) by First, one K and Apply(U L',−).
Take First again. This gives Z_1 at terminal D, while one additional
Apply(U L,−) gives Z_1 at terminal L. Use receiver R. Every ordinary
stage after g uses K,U or H(p,q′), always with the specified p.
Make c arbitrarily large and choose its parity so the total number
of stages after g is odd. From R Z_1 the initial transition and these
resets thus leave state 1 at g, also when D is odd. Supply c−e further
arbitrary operands, obtaining x with Js+D operands as claimed.
For instance, if there are u ordinary operations excluding the c
copies of K, choose n′=2B+u+e+1, c=e+n′. This gives at least B
further inputs at fixed residual count. Taking B sufficiently large
gives J(n′−Js−D)>D+1 and hence completeness by C068. See
[the chain](../formal/FrontierResearch/SingleDualChain.lean) and
[the gain](../formal/FrontierResearch/SingleDualAction.lean).

## Independent checks and limits

Run `python3.12 notes/2026-12-14-single-cycle.py` from the root.
The [control](2026-12-14-single-cycle.py) builds all three prescribed
operators and the entire chain from K,U. The [saved output](../results/single-cycle.txt)
counts actual K,U contractions in a memoizing evaluator for the full
chains. This includes checks under the remaining binder of partial
U terms in LLDDL and excludes cache hits. Only literal equality of
the reduced bodies with the same fresh name allows sharing these
partial terms. No general extensional equality is assumed.

The LLD chain took 20 inputs to 17 residual operands. LLDDL took
38 to 35. Both retained three further distinct operands. The control
chooses a short c with the necessary parity and gain. At terminal L
it specifies only the first 70 entries of L′, since the higher entries
are unused. The formal proof specifies k+3 for both endings.
Separate executions compare both transitions, each state list length,
the K,U and actual H controls and the exit. LDLLDDL and LLDLD test
the complementary parities with one H per state and no full chain.
Limits are UNKNOWN. These finite checks cover four words. The quantified conclusion comes from Lean.

Can a decision be obtained with **no** leading copy? The additional
obstruction at r=1 from [C067](2026-12-14-single-short.md) already
rules out reusing this test unchanged. [Q004](../research/questions/Q004.md)
for arbitrary trees remains **open**.
