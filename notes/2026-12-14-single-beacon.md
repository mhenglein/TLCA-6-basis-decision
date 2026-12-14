# A closed program for a leaf followed by a tall perfect tree

Under [closed β](../research/problem.md), the rule

    U a b z → b z F_h[z] (a z) z

forms a basis with K at every h≥7. Here F₀[z]=z and F_(h+1)[z]
is the square of F_h[z]. See [SingleBeaconTable.tall](../formal/FrontierResearch/SingleBeaconTable.lean).
This shows why the [leading-list exclusion](2026-12-14-single-activation.md)
needs a nonleaf first block. The proof programs the controls
inside a closed term. The same program works on irregular trees
described below. The bound seven is sufficient. A different
construction reaches [six](2026-12-14-single-six.md) and
[five](2026-12-14-single-five.md) in ordinary mathematics. A [change of list](2026-12-14-single-height-four.md) reaches four.

Write R=F_h and [i]v for i K layers. Use ordinary K,U reductions
with substitution and application congruence. Define

    W(f,g)=U f ([2]g),             W(f,g) z → g (f z) z,
    A(v)=U (K v) K,                A(v) z → z v z,
    H=W(K,U),                     H v → U (K v) v,
    p=U K (K K),                  p v → R[v] v.

Set t=3 at odd h and t=4 at even h. Put b=t+3, so h−b is positive
odd. The point is to build a uniform closed G acting by

    G r → [t−1]r     on r=r(x)=W(Lr,U x)   for arbitrary x.

In particular it erases two or three arbitrary operands. We first
give the program assuming the finite table below, then construct
that table with pure K,U terms.

## The useful table

Take pure L,Lr. In each use of G let

    y=[t]r,   q=W(L,U y),   v₀=q,    v_(i+1)=H v_i.
    c₁,...,c_b = [1]r,...,[t]r,U y,[1] (U y),[2] (U y).

The table is

    q q → H q,      q v_i → [3i−1]H     for 1≤i<b,
    q v_b → [3b−1]K,
    q c_i → [3i−2]K    for 1≤i≤b,       q r → [t−1]r.

Indeed v_i z → q z B₀(z) ... B_(i−1)(z), where each B_j stands
for the three operands R[z], K v_j z, z. For i<b one gets v_i v_i → v_(i+1),
since for i>0 H receives the very last v_i. Likewise v_b v_b → K v_b.
Thus R[q] → K v_b, by alternation, so p q → v_b. On the other hand
v_i c_i → v_(i−1) since K selects the penultimate slot K v_(i−1) c_i.
Consequently

    p q c_b ... c₁ r → q r → [t−1]r.

For a list of stages put send([],B)=B and
send(f::l,B)=W(f,send(l,B)). This applies the stages successively
and puts their inputs, most recent first, after B's argument.
Use

    G=send([K repeated t times,U,K,K,U L],p).

It sends precisely the listed arguments to p, since q=U L ([2] (U y)).
The earlier active controls now all arise internally.

## From G to the ordinary closed projection

The stage list [K,K,K,K,K,U,K,K,U Lr] sends x to r([5]x).
Group its last t−1 stages together into P=send(last stages,G).
This program applied to the appropriate intermediate value returns
r([5]x), since G erases those t−1 pending stage inputs. Prepend
groups of t−2 stages at a time, from the end of the remaining list.
For each group f replace P by send(f++[P],G). This is possible
exactly since 9−(t−1) is a multiple of t−2 in both cases. The same
erasure gives P x → r([5]x) at the end.

The appender Lr has width 23, so r(v) z supplies z with 27 entries,
the last two v z,z. Set e=[25]K. Then

    D=W(P,A(e)),         D x → r([5]x) e r([5]x) x → [2]x.

Here the e selector returns ([5]x) e and drops the last e. The [Lean proof](../formal/FrontierResearch/SingleBeaconStage.lean)
takes x=F, an inert name. The calculation yields D F X X =β F.
D contains only K and U. By [SingleTrace.bare](../formal/FrontierResearch/SingleTrace.lean)
this yields a head path. Use [SingleCriterion.trace](../formal/FrontierResearch/SingleCriterion.lean)
with swap=true, ps=[dot,F_h], qs=[], first=dot and rest=[].
The projection depth is two. The earlier proof of the criterion
recovers the actual binders. No η is used.

## Appenders

A width-w appender C sends z a list of w arguments. Extend it by
three or four arguments, respectively, using

    U (K v) C            which appends R[z],v,z,
    W(C,U (K v))         which appends z,R[z],v,z.

Write Plain(w,V) for A(V) extended by threes with v=K to width w
when w=2 mod 3. Its first slot is V. Put

    d=h+53,   f=h+123,   s=2h+200,   k=s+7,
    J=Plain(11,[d+21]K),   B=[f]K,   A₀=[s]K.

Start C₀ at Plain(11,A₀), extend twice by four with v=K, obtaining
width 19. Take Lr=W(U(K K),C₀), width 23. Indeed for any C of width w
beginning with V we have

    W(U(K u),C) z → C (U(K u) z) z
                  → z V R[V] u V ... z

of width w+4. In particular r(x) z starts with A₀,R[A₀]. Also
J J → [d]K since its first entry receives 21 arguments, whence
R[J]→[d−h+1]K=[54]K. Likewise R[A₀]→[s−h]K.

Take L=W(U(K B),C), where C starts with A(J) and gets the prescribed
extensions below. Then q z → z on k slots numbered from zero, with
the first five J,R[J],B,J,U(K B) z and the last two y z,z. In fact
the L part gives k−4 slots, then z,R[z],y z,z. Each extension of
C adds three or four slots to the L part just before its last z.
The prescribed value v in a new extension occupies index 3 plus
the sum of extension lengths so far. Thus all the indices below
can be programmed. Start at position 3, fill each successive gap
by threes and fours and set v at the last extension of that gap.
Unspecified values may be K.
[SingleBeaconSlot.slots](../formal/FrontierResearch/SingleBeaconSlot.lean)
constructs one L simultaneously for all specified entries and
for every y,z. At the intermediate stage each new specified entry
is at the penultimate position. At the final stage the j-th entry
has offset j−5 in the variable middle list of length s. The final index is s, giving width
s+7=k. The gaps are 3 or at least 6.

## Zero-based dispatch table

At an index j selected by K the following slot is dropped, so the
value at j gets k−j−2 more arguments. To produce [a]K prescribe
[k−j−2+a]K there. Apply this for each c_i with a=3i−2 at indices

    c₁, c₂, c₃             29, f−24, s−33
    c₄ only when t=4       s−h−47
    U y, K(U y), [2] (U y)  42, 53, f.

For r without padding take j=s−36 and prescribe [k−j−4]K, so
the next selection is the penultimate marker y r → [t−1]r.
The derivation of the indices follows.

* On r or [3]r the term r J puts J on A₀ and 26 more, giving
  [s−11−26]K before slot 1 or 4.
* On [1]r the result r R[J] gives [54−27]K before slot 2.
  On [2]r use r B → [f−27]K before slot 3.
* On z=[4]r the first four slots disappear, giving r(U(K B)z)
  before slot 5. Its inner call to U(K B)z on A₀ sends z four
  operands, leaving r on the remaining 26 slots. The first of
  those is R[A₀]. Thus r R[A₀] gives [s−h−27]K and there are
  25 more erasures. The resulting index is 5+s−h−27−25.
* On U y, J R[J] gives [54−11]K, then three more slots are
  supplied before slot 2. On K(U y), R[J] sees four extra
  operands before slot 3. On [2] (U y), B sees four before slot 4.

Finally q J starts with J J, so at slot j=d+1 prescribe
[k−j−2+s−1]K to get q J → [s−1]K. In q v_i the application
v_i J now supplies those 3i extra entries before slot 1, so
K selects j=s−3i. Put [k−j−2+3i−1]H at these positions for
0≤i<b, with K instead of H at i=b. At i=0 the last argument q
is supplied to H. This completes the table.

For clarity the prescribed indices in increasing order are
29,42,53,d+1,f−24,f, optionally s−h−47, s−36,s−33, then
s−3b,s−3b+3,...,s. They are disjoint for all h≥7.

## Irregular second blocks

Fix b=6 or b=7 for the whole tree. Generate a block R by

    A ::= F_b | (A A) Z
    R ::= A A

Every Z is an arbitrary nonempty tree on z. Occurrences of A may be
generated independently. Use h equal to the literal left depth of R.
It is b+1+2n for some n≥0. The left spine of R still begins with
z z. Thus R[J] starts with J J and has h−1 more operands to erase.
The calculation for R[A₀] is unchanged too. These are the only two
equations in [Fits](../formal/FrontierResearch/SingleBeaconGate.lean)
apart from the size condition. The whole table and the descent
still apply. F_b[q] returns v_b. A pair of branches returning v_b
gives K v_b, which erases the following Z. By induction every A[q]
returns v_b and R[q] returns K v_b. See
[SingleBeaconStageTree](../formal/FrontierResearch/SingleBeaconStageTree.lean)
and [irregular](../formal/FrontierResearch/SingleBeaconTable.lean).

## Literal checks

Run `python3.12 -B notes/2026-12-14-single-beacon.py`. The
[checker](2026-12-14-single-beacon.py) interns raw terms and reuses
completed head paths, charging all unshared steps. It checks the
table, the decoder with arbitrary fillers, the exact probe and
both shorter and longer argument lists. For distinct inert names,
D X Y reduces to K X, D X Y F to X, and D X Y F Z to X Z.
The two additional inputs in D F X Y U K survive in order.
All [twelve cases](../results/single-beacon.txt) passed, with a
limit of 330,000 terms and recursion depth 5,000. Mixed cases
use a right branch (F_b F_b) (z z) independently of a left branch
grown in two-step increments. The height column gives left depth.

At perfect height seven this D contains 15,550 primitive leaves
and takes 84,477,420,514 grouped calls to reach the bare name.
Lean proves existence and can use different fillers at unspecified
slots. The counts belong to the concrete Python witness. Neither
this count nor the threshold is a minimality claim. See the
[seven-command test](2026-12-14-single-signal.md) for a different
family of choices with a proved finite bound.
