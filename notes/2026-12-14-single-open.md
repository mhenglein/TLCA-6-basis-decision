# Removing two operands on a supplied open term

Consider Q[z]=z ((z z) (z z)) and U a b z → b (a Q[z] z) z.
The [fixed table](2026-12-14-single-table.md) and the
[changing-state test](2026-12-14-single-shift-test.md) both reach
only one layer. Yet a universal bound of one on passes with active
continuation to bare X fails.

Take G=U K K, so G v → Q[v]. The [literal program](2026-12-14-single-open.py)
specifies an open t with a single free X and a pure term A.
In the notation of [SingleFollow](../formal/FrontierResearch/SingleFollow.lean)
the finite counterexample is

    Pass c G t [F,F,U,A,F,F] [U,A,F,F] 29487
    Active c 0 t [U,A,F,F] 1290

where c is the body above. Thus the pass gains 6−4=2. This is a
**computational result with an ordinary interpretation**. The
input t already contains X. Two initial operands are active.
This supplies neither D X F F →* X for pure D nor the test on a
fresh input with only inert fillers in
[SingleThreshold.trace](../formal/FrontierResearch/SingleThreshold.lean).
The [closed β](../research/problem.md) basis question remains **open**.

## Construction

Use [j]v for j layers of K. Put

    w(f)=U (K f),   W(f,g)=w(f) g,   put(v)=w(K v)
    J(v)=W(put(v),put(K)),           H=W(K,U)
    A=J([9]K),                      h=[9]X,    y=[2](U h).

The appender J(v) supplies v,K and the original argument. Make
Seven(n) from J([n+13]K) by twice replacing B by W(B,put(K)).
Each replacement adds two operands. Take p=230, k=461, and use
the [prefix construction](2026-12-14-single-inner.md) to build C
of width 459 with the following first p entries, default K.

| Position | Entry |
| --- | --- |
| 0,1,2 | Seven(60), Seven(120), Seven(180) |
| 42,54,61,121 | [416]K, [405]K, [598]K, [1020]K |
| 159,200,201 | [298]U, [470]K, [257]H |
| 211,222 | [248]H, [236]K |

Number slots from zero. Put t=W(C,U y), Y=H t and M=U (U h) U.
The first three entries are width seven. Q on each loses eight
layers from its self-square result. The trigger calculations of
[the state test](2026-12-14-single-shift-test.md) therefore use
positions 54,159,42 for t H, t U, t M respectively. They give
K, M, K M. Also Q[A] gives K by the width-three calculation.

In t t the jump at 61 goes to 661, which reads slot 201 in the
outer table, giving H t. In t Y, the same jump reads slot 200 of
the longer list from Y, jumping again to 1133 and reading slot
211 in the outer list. This gives H. Finally t (K Y) jumps at 121
to 1143, reading slot 222 to give [2]Y. Thus

    Y Y → t (t Y) Y → t H Y → K Y
    Q[t] → t (Y Y) → t (K Y) → [2]Y
    Y U → t (t U) U → t M U → M
    M A F F → A (h Q[A] A Q[F] F) F F → X.

Here h receives nine arguments. But Q[Y] → Y ((K Y) (K Y)) → K Y.
In fact Q[Y] cannot be β-equal to [2]Z for any Z. Otherwise applying
both sides to a dummy gives Y =β K Z, so Z =β Y Y =β K Y. Then
Y =β K (K Y) and Y U A F F =β Y. The calculation above gives
Y U A F F =β X. This contradicts the different normal forms of
X and K (K X). This excludes repeated two-layer returns with this Y.
It gives no general exclusion.

## The head run and the origin of X

Run `python3.12 -B notes/2026-12-14-single-open.py`. The
[output](../results/single-open.txt) records a direct operand-stack
execution without reusing reductions and a second evaluator that
caches head paths. Both keep labels on the input copies.
A label T stands for the entire term t. Unpacking it is free.
The term has a partially applied U at its head. Expansion inserts
no further labels. Removing every label therefore projects the
recorded execution to an ordinary grouped head path. The direct
untagged run also reaches bare X in 30,777 contractions.

Here is why stopping just before the last unpacking gives the stated
pass. Follow the selected occurrence backwards from that head label.
Use the same left and right origin clauses as Active with a terminal
hit on T at the specified stack. Keep Pass and Walk on the terms
obtained by erasing labels. A backwards K or U step is exactly the
split into a walk in the fired body and a continuation in the selected
input, as in SingleFollow.push. A backwards unpacking cannot have
supplied the selected label from inside its expansion, which contains
no T. Under a left context it acts as the identity on a pass through
the operator after erasing labels. Thus its cost is zero. The origin
lies inside the initial G T, since the stack is label-free, and
within that application only T can supply it. The terminal hit at
this T fixes the final stack. The continuation to X comes from within
the expanded t because its four operands contain no X.

For a separate check substitute five different labels carrying
different free names at the leaves of Q. The last label entered
and the final free name both belong to the rightmost copy. Appending
K,U as surplus preserves them in order and leaves the gain unchanged.

**Next question.** Can a pure program build and reuse an input with
this gain from a fresh X, paying for its construction and every
active operand? The [general question](../research/questions/Q004.md)
remains open.

## An infinite family of open equations

Let d≥2 be even and replace Q by Q_d=z F_d where F₀=z and
F_(i+1)=Fᵢ Fᵢ. Keep the payload h=[9]X. Take N=d+60, p=5N,
k=10N+1 and A=J([d+7]K). Replace the slot table by the following.

| Position | Entry |
| --- | --- |
| 0,1,2 | Seven(N), Seven(2N), Seven(3N) |
| 44, N−6, N+1 | [10N−46]K, [9N+5]K, [13N−2]K |
| 2N+1, 2N+41 | [22N+20]K, [8N−44]U |
| 4N, 4N+1, 4N+11, 4N+22 | [10N+10]K, [6N−3]H, [6N−12]H, [6N−24]K |

These positions are strictly increasing and below p. In the
[trigger calculation](2026-12-14-single-shift-test.md), e_w(Q_d)=w+d−1,
since the inner perfect tree drops d−1 more operands after its
first square. Thus the H, U and M tests select N−6, 2N+41 and 44,
and Q_d[A] gives K. The jump from N+1 lands at k+4N. On t this
reads slot 4N+1, while on Y it reads 4N and jumps to
2k+1+4N+10, reading 4N+11 in the tail. The jump from 2N+1
lands at 2k+1+4N+20, reading slot 4N+22. The padding rules above
give exactly the same three responses H t, H and [2]Y.

Hence t t → Y and Y Y → K Y. Successive squares starting at Y
alternate K Y and Y. At positive even d we obtain F_d[t] → K Y
and F_d[Y] → Y. Therefore Q_d[t] → [2]Y and Q_d[Y] → K Y.
The proof that a second two-layer return is impossible is unchanged.
This is an ordinary argument about β equations. It asserts no
uniform tagged pass or closed classification.

Run `python3.12 -B notes/2026-12-14-single-open-even.py`.
The [direct checks](../results/single-open-even.txt) at d=2,4,6
all recovered the gain-two event and bare X. At d=8 the million
stack operation cap was reached. The saved UNKNOWN line summarizes
that timeout. The checker now catches it and prints the summary.
A separate retry with five million operations passed at height eight.
Run `python3.12 -B notes/2026-12-14-single-open-even.py --retry`
for that case alone. The last entry was after 1,119,961 calls and
its continuation took 1,852 more.
