# A finite table for arbitrary inner trees

For a finite list of trees on z consider K together with

    U a b z → b (a Q₁[z] … Qₙ[z] z) z.

Work under [closed β](../research/problem.md). This is an
**ordinary proof**. It uses existing Lean theorems for the negative
direction and to turn a return into completeness. The compilation
of a finite table has separate computational checks.

## A decision with different factors at every link

Write F₀=z and F_(i+1)=Fᵢ Fᵢ. Allow any mixture of the following
blocks, independently at each list position.

* A single Fᵢ.
* A right comb of h links, each left factor z.
* A chain A₁ (A₂ (… (A_h z)…)) of h≥1 links. Each Aᵢ can be
  **any** perfect tree F_d, choosing d separately at every link.
  Require just the last factor A_h to be a nonleaf.

Then the pair is a basis **if and only if both tests pass**.

1. Some chain or comb at position i has at least n−i+2 links.
2. In the entire body at least one occurrence of a or z has even
   depth, or one occurrence of b has odd depth. Count every edge.

An isolated perfect tree never supplies test 1. The empty list fails.
The last-factor condition is only on the third class. Removing it
would incorrectly accept the single block (z z) (z z) as a chain
with factors z z and z. Its failure follows from
[SingleShadowDecision.witness](../formal/FrontierResearch/SingleShadowDecision.lean).

Test 2 matters. For Q₁=z and Q₂=F₂ (F₁ (F₂ z)), all paths in Q₂
have odd length. In the body the first Q is at depth five and
the second at four. The a is at depth five and the b at two. Thus
test 1 passes and test 2 fails. With Q₂ alone, test 2 also passes
because a has even depth. The same tree supplies a deep projection
in both cases.

For necessity use [SingleThreshold.depth](../formal/FrontierResearch/SingleThreshold.lean)
for parity and [SingleShadowRho.necessary](../formal/FrontierResearch/SingleShadowRho.lean)
for the threshold. Write ρ for zero at a leaf, one at a nonleaf
perfect tree, and max(ρ(left)−1,ρ(right)+1) otherwise. Completeness
requires some ρ(Qᵢ)≥n−i+2. On every chain above ρ≤h by induction.
The threshold is at least two. This proves necessity also for n=0.

## A positive test for unrestricted blocks

Evaluate one chosen block Q with a shared finite table. Start every
leaf at depth 0. A value is a marker depth j≥0 or a name. Operands
are ordered. The rules for the pair (a,b) are these.

* If a is a positive depth j, return j−1 without inspecting b.
* Otherwise consult the table. At a previously seen pair reuse its
  answer. At a new pair one may always create a fresh name. If b
  is a depth j one may instead return depth j+1.

Only evaluated pairs need entries. Number the names 1,…,s in order
of creation. An entry creating a name always gives a higher number
than every name in either argument. There is a finite search for a
table giving depth at least the required threshold, since each fork
offers at most two choices and fresh names are canonical. Evaluate
left before right. No bound on the size of Q is assumed.

A successful table for one slot suffices under test 2. Failure carries
no conclusion. To see how this proves the decision above, for a comb
choose a return at every fork. For the third class, inside each F_d
use a name S₁ for the pair of two unpadded markers, then Sᵢ₊₁ for
the pair Sᵢ,Sᵢ as far as needed. Now return at every link of the
chain. At the last link the operator has a name, so the request at
depth zero cannot conflict with the definition of S₁. Every earlier
link receives a positive depth. No such request was used to make a
name. Hence the result has depth h.

The proof extends to factors Aᵢ of arbitrary shape under two conditions.
Require ρ(Aᵢ)≤h−i+2, and require that A_h z occurs as a subtree of
none of the factors. Then ρ of the chain is still at most h. Give
each nonleaf subtree inside the factors a distinct name, identifying
equal trees. Different subtrees have different pairs of children.
The only possible clash with a return is at the last link, and its
absence is the second condition. This subsumes both kinds of chain,
including all-leaf factors. For perfect factors with A_h nonleaf,
A_h z is imperfect and every subtree of a perfect tree is perfect.

## Realizing all the table entries

Write [j]v for j nested K applications. Let t=t(y) be the marker,
with arbitrary payload y. Interpret depth j by [j]t. Each name i
will have a fixed pure K,U program Sᵢ. Row zero is t and row i is
Sᵢ. The equations must hold for all y, including under a binder.

Use the [inner operations](2026-12-14-single-inner.md) with
w(a)=U ([n]a), W(a,b)=w(a) b and put(v)=w(K v). Then

    W(a,b) x → b (a x) x,       put(v) x u → x v u.

The arrows allow several β steps and reduction in arguments.
An appender C of width l sends x to x applied to l operands.
Positions start at zero. For any p≥2 the first p operands can be
programmed at width 2p−1. Start with W(put(v),put(w′)) giving
v,w′,x. Prepending v to an existing prefix replaces C by W(put(v),C),
increasing width by two. This uses put(v) with a following argument,
as in [SingleInnerPrefix](../formal/FrontierResearch/SingleInnerPrefix.lean).
Two extensions append these operands to C x.

| Operation | Added operands |
| --- | --- |
| W(C,put(v)) | v,x |
| W(C,W(put(v),put(w′))) | v,w′,C x,x |

Row zero is t(y)=W(C,U y) for an appender C. Its final two operands
are y Q₁[x] … Qₙ[x] x and x. In particular every row ends in its
input. Let m be the greatest depth used as a right argument in any
table entry, or zero if there is none. Put

    B = m+4s+4,     p = B+m+2,      L = 2p−1+4s+4,
    L₀ = L,         Lᵢ = L+4i+2  for i=1,…,s.

All rows start at prefix width 2p−1. For row zero use s extensions
of four, an extension of two, then the marker's final two operands.
For row i>0 use an extension of two, then s+i+1 extensions of four.
The resulting widths are L₀,…,L_s.

Fix one row of width D. For each j=0,…,m let eⱼ be D−1 when this
row returns depth j+1 on depth j, and B+j otherwise. Store

    [L+eⱼ−j−1]K    at position j.

For input [j]t the first j operands are lost. The marker t receives
this stored term and puts L operands on it. The remaining padding
skips eⱼ−j−1 more operands. Thus bare K starts at position eⱼ.
At D−1 it produces K ([j]t), the required return. To produce a name
Sᵤ at any earlier selected position e, store [D−e−2]Sᵤ there.
K takes that operand, drops the next and the remaining D−e−2 operands
remove the padding.

For input Sᵢ the first selector is used. It now receives Lᵢ operands,
so K starts at e₀−4i−2. The required output is always a name and
uses the same storage rule. There are no collisions.

* If e₀=B, the positions for names range from m+2 to B−6. They
  are distinct and precede all B+j positions.
* If e₀=D−1, the positions are D−3−4i. In a pure row these are
  the second positions of four-operand extensions, counting backwards
  from the last extension with index zero. In row zero the final
  four operands follow the extensions, so use index i−1 there.
  Each such position lies after the programmable prefix.
* The initial selectors use 0,…,m. All B+j lie below p and after
  the selectors. Only required answers are stored. Unused positions
  that need a value can contain K.

The selector exponents are nonnegative by construction. The first
selector exists even if the row never receives depth zero. Build
rows in descending name order, then row zero. Only larger names
occur in the stored constants. No recursion, extra primitive or
free variable is needed in a pure row or in C. This realizes every
requested equation. Induction on the evaluated tree gives

    Q[t(y)] =β [H]t(y)

for each depth result H. A positive depth on the left simply drops
the right argument, as required.

## Recovering the actual closed basis

At position i the receiver U ([i−1]K) K selects Qᵢ and consumes
n−i layers. The extra final z is already counted. Under test 1
at least two layers remain. The construction in
[SingleInnerSave](../formal/FrontierResearch/SingleInnerSave.lean)
applies with the pure C above. Its seed sends the two stages U and
w(C), and its repeated use increases the payload padding by at
least one per round. The decoder selects the penultimate operand
of t(y) with [L−2]K. See
[SingleInnerDecode.high](../formal/FrontierResearch/SingleInnerDecode.lean)
and the [ordinary calculation](2026-12-14-single-inner.md).
This gives a closed program of depth greater than one. The order
is allowed because b is outside. Apply SingleThreshold.finish
with the **whole-body** parity test. We use no η cancellation or
assumption that the selected block alone has both leaf parities.

## Comparison with the earlier positive tests

Choosing a return whenever possible gives the rank calculation of
[C077](../research/claims/C077.md). The table also includes the
equal-weight test, even when the no-subtree hypothesis above fails.

Here wt(z)=2, wt(z B)=3+wt(B), and wt(A B)=1+wt(A) at nonleaf A.
For factors of common weight w, use these rules on the fly.

* When the operator is a name of weight w and the input is a
  marker depth, return its successor.
* Otherwise, when a table entry is needed, give the new name weight
  3 plus the input weight for operator depth zero, or 1 plus the
  operator's weight for a named operator. Marker depths have weight
  two. Reuse entries as before.

Every nonleaf tree of weight at most w gives a name of exactly its
weight. At z B the right tree has lower weight. At A B with nonleaf
A the left name has weight below w, so the right result is irrelevant.
These are the two induction steps. Each chain link therefore returns.
Both earlier positive tests supply a parity mismatch at the required
height by [the prior proof](2026-12-14-single-inner.md).

## Evidence and limits

Run with Python 3.12 from the repository root.

```
python3.12 -B notes/2026-12-14-single-table.py
python3.12 -B notes/2026-12-14-single-table.py --retry
python3.12 -B notes/2026-12-14-single-table.py --parity
```

The [checker](2026-12-14-single-table.py) uses the same list corpus as
[C078](2026-12-14-single-shadow.md) and its independent implementation
of the old verdict. Repeated table requests share one answer. The
[record](../results/single-table.txt) distinguishes adding the positive
test alone from also using the older whole-body parity exclusion.

| Through nine total block leaves | Basis | Nonbasis | Unknown |
| --- | ---: | ---: | ---: |
| C078 verdict | 1,901 | 3,225 | 1,792 |
| Also accept the new tables with a parity mismatch | 3,044 | 3,225 | 649 |
| Also reject all aligned bodies | 3,044 | 3,234 | 640 |

The table height agreed with the predicted link count on 84 chains
of one to four links with factor heights 0,1,2 and the stated ending.
The six additional literal controls include the same Q₂ with and
without the preceding leaf. In the bounded corpus there are 28
aligned bodies, nine outside the previous exclusions and one giving
the high return. Its list is z followed by the chain with factor
heights 0,1,2 in that order. Both ways of checking alignment agree.

For each of the 1,143 additional positives, the script builds a pure
K,U program and checks a projection using identical inert arguments,
then distinct arguments with a surplus sentinel. It constructs the
body by substitution. A separate operand stack checks every result
using the inner list directly, primitive contractions and previously
verified paths. All 1,143 passed. At default recursion depth 1,141
finished and two were unknown. The second command checks only those
two at depth 5,000. There are 1,042 programs at depth two, 72 at depth three, 27 at depth four and two at depth six. The stack checked 10,800,026 rows. The
largest program had 4,005 leaves. The limits were 350,000 interned
terms per program and 128 operations per replay row. The digest
covers the first 1,141 rows of program statistics, in enumeration
order, each encoded as a prefix body and a tuple giving depth, width,
leaves, grouped calls, replay rows and interned terms.

This is a sufficient test on unrestricted trees. Among single blocks
of five leaves it still leaves z ((z z) (z z)) and (z z) (z (z z))
undecided by this table. In fact for perfect factors ending in
a leaf the largest attainable marker depth in this table equals
the number of initial factors of even height before the first odd
one, or the entire length if all heights are even. If the pair
of two depth-zero markers produces a name, every positive-height
perfect tree gives a name. The last link gives a name and then
each earlier link must also give a name. Otherwise F_d alternates
between depths zero and one. An odd factor resets the suffix to
depth zero, while an even one can raise its depth by at most one.
Always returning when possible attains the bound. This is a limit
of the table. A [changing state](2026-12-14-single-shift-test.md) settles (z z) (z (z z)) positively. Does z ((z z) (z z)) admit a closed projection of depth two? A [gain on a supplied term](2026-12-14-single-open.md) needs further work. The general
[one-repeat decision question](../research/questions/Q004.md)
remains **open**.
