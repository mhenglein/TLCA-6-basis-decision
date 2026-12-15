# A finite positive test that changes the returned term

This generalizes [the mixed example](2026-12-14-single-shift.md).
Work under [closed β](../research/problem.md) with K
and U a b z → b (a Q[z] z) z, Q any application tree on z. Keep
the meanings of [q], w, W, G, H, t, C, S_a from that earlier note.
In particular H=W(K,U), H v→W(v,v), S₀=t, S_(a+1)=W(S_a,S_a).
The identity for H uses n=1.

## Test

For a formal origin j, assign z the value S_j. Read bottom up.
Treat j as a common formal offset, so no actual choice of j
affects the rules. Unknown entries fail unless erased.

* [q+1]B applied to anything gives [q]B.
* K on any known B gives [1]B.
* H on S_l gives S_(l+1).
* S_l on [q]K gives [q+1]K. S_l on [q]H gives K.
* S_l on [q]S_b gives

      S_(b+1)          if q=0 and either l=b or l=b+1,
      [q−1]H           if q>0 and l+q=b,
      [q+1]S_b         if l+q<b, or q>0 and l+q>b.

When the result is [d]S_(j+c) with d≥2 and c≥0, the pair is a
basis. For example put B₀=(z z) (z (z z)) and B_(a+1)=z B_a. Every B_a works because
the innermost result is [2]S_(j+1), then the comparison has q≥2
and l+q>b at every subsequent z, so d=a+2,c=1. A different example
is z((z z)((z z)(z z))) with d=2,c=2.

## Programming

Use the earlier appender for t with width k=2p+1. Choose one upper
bound N for every l+q and b in all shifted calculations j=0,c,…,mc
below, including the final trigger index (m+1)c and auxiliary b+1
when l=b+1,q=0.
Take any odd w>N+3 for the width of V_q, constructed as before by
extending a width-three appender (w−3)/2 times. In this note the
integer w as a subscript or number is distinct from w(f)=U(K f).
For Q nonleaf, assign an integer e_w(Q) recursively on its head spine

    e_w(z B₁ … B_l)= l−1                       if B₁=z,
                   = l−1+w+e_w(B₁)            otherwise.

Thus if V is a width-w appender starting at [n+2w−1]K then
V V'→[n]K for any width-w appender V' and Q[V]→[n−e_w(Q)]K
whenever n≥e_w(Q). In the nonleaf first-child case apply the
inductive K tower to w arguments of V, then l−1 more. Set e=e_w(Q).
A successful Q cannot be a leaf.

Choose n_q widely spaced for 0≤q≤N+2, e.g. multiples q+1 of
10(e+w+N+10). Set V_q to start with [n_q+2w−1]K. As before use
y=[2](U h), M=U (U h) U. Prescribe slots as in [the example](2026-12-14-single-shift.md),
except for the following positions. Here q ranges from 0 through N.

    input       position i               value V_i
    [q]H        n_q+q+1−w                [k−i−2]K
    [q]K        n_q+q+3                  [k−i+q−1]K
    U           n₂−e−2w+1                [k−i−4]U
    [q]M        n_q+q−e−w−3              [k−i−3]K

On H the term V_q(V_q V_(q+1)) gives [n_q−w]K before slot q+1.
On U the first V₁ argument V₀ Q[V₂] V₂ gives [n₂−e−w−1]K.
The dispatcher therefore gives [n₂−e−2w−1]K before slot 2.
On M the term B in the earlier calculation gives [n_q−e−4]K
and the dispatcher is [n_q−e−w−4]K before slot q+1. Thus these
rows return K,[q+1]K,M,[q+1]M respectively. The four positions
and the jump start n_q+1 are distinct. In particular q<w prevents
the H conflict. The n₂ row for U is below its M row by w−2.
All other spacing requirements are strict by the choice of n_q.

For [q]S_b change the old tests by running b=0,…,N for every q.
The start position is again n_q+1. On success b=q use [k−s−4]H.
For all other b, including b<q, use [k−q−s−4]K. Choose the pairs
of slots above all previously prescribed positions, disjoint as
in the earlier note, and take p above them all. The output at b=q
is H t→S₁ if q=0, and [q−1]H otherwise. For b≠q it is [q+1]S_b.
The absence of an absolute bound on p is harmless for finite N.

## Induction

On l, S_l([q]K)→[q+1]K and S_l([q]M)→[q+1]M. Also
S_l([q]H)→K and S_l U→M. In the H step the first application
returns K, the second yields K K, and the last argument is erased.
All uses require at most l+q in the underlying table.

For S_l([q]S_b), the strict lower and equality cases are exactly as
in [the example](2026-12-14-single-shift.md). If q>0 and l+q=b+1 with l>0, the first S_(l−1)
gives [q−1]H. The second S_(l−1) gives K, so the final application
gives [q+1]S_b. If q>0 and l+q>b+1, the two applications instead
give [q+1]S_b then [q+2]S_b by induction, with the last operand
removed. The l=0 base is programmed directly. Finally for q=0,l=b+1
one has S_(b+1) S_b→S_b(S_b S_b) S_b→S_b S_(b+1) S_b→S_(b+1).
This proves all test rules by congruence for sufficiently large N.

## Building the witness

If d≥2, take L=d−2+m(d−1)≥14 with m any large enough positive
integer. Use m+1 instances of the successful Q calculation at
j=0,c,…,mc, with a single N large enough for all of them, and
for the final trigger at (m+1)c. This is finite and independent
of the actual width of the appender. Wrap the initial program
W(U,W(w(C),G)) with d−2 wrappers W(f,·), and at each iteration
wrap W(P,G) with d−1 wrappers W(f,·). A wrapper on x changes
the next input to f x and leaves x at the end of the stack. Hence
there are exactly d arguments for the returned [d]S to erase
at every stage. In construction order choose the L wrappers with
f equal to K,K,U and L−3 more K's. This yields

    P x → S_((m+1)c)([2](U h)),    h=[L−3]x.

To allow Q[K] of arbitrary rank, choose a width-three appender A
beginning with [e₃(Q)+5]K. The head-spine lemma gives Q[A]→K.
Take B=W(w(K U),w(K A)) so B v→v U A v, and D=W(P,B). Then
for v=P x one obtains

    D x → v U A v x → M A v x
        → A ((U h) Q[A] A Q[v] v) v x
        → A (h Q[A] A Q[v] v) v x.

The appender A supplies three more arguments before v,x. Thus h
sees 4+3+2=9 arguments, leaving [L−12]x at depth ≥2. Use the
actual last binder of D and [SingleThreshold.finish](../formal/FrontierResearch/SingleThreshold.lean), since the order is
allowed and a has even depth four. No η. If Q[K]→K one may use
the older shorter decoder with L≥10 and depth L−8.

## Controls and scope

Run `python3.12 -B notes/2026-12-14-single-shift-test.py`.
The [checker](2026-12-14-single-shift-test.py) uses the finite rules
directly, verifies the change of origin on four additional shifts
for each accepted tree, and compares with the
[fixed marker](2026-12-14-single-table.md). Through nine leaves
there are 271 successes on single blocks, of which 68 are additional
positives among the 640 unknown lists of C091. At ten leaves on a
single block there are 685 successes including 136 additional
positives. Every extra case lies outside the earlier exclusions.
The infinite family with outer z applications was also checked
from zero through 100 extra leaves. See the
[results](../results/single-shift-test.txt).

This is an ordinary proof. The [explicit certificate](2026-12-14-single-shift.md)
checks one example by congruence. The other computational counts
test the abstract rules. No necessity result is claimed. In particular for
Q=z ((z z) (z z)) the output is only [1]S_(j+2). Neither this test
nor C091 decides that rule. Can the square at the second stage
both change the returned term and add a layer? The [open pass](2026-12-14-single-open.md) explains why a single observed gain would still need a closed construction.
