# A finite search for closed programs with seven commands

For K and U a b z → b z R[z] (a z) z, let R be any application tree
on z with N leaves. The [algorithm](../formal/FrontierResearch/SingleSignalDecision.lean)
decides whether any table in the class below succeeds, even though
the padding in a command is initially unbounded. Success proves
[closed β](../research/problem.md) completeness. Failure is inconclusive.
In fact on perfect R the search misses infinitely many bases.

Use [the previous construction](2026-12-14-single-beacon.md) with
t=3. Put v₀=q and vᵢ₊₁=H vᵢ. For clarity H v reduces to U (K v) v,
and [m]x denotes m K layers. The last step of the construction needs

    R[q] =β K v₆.

The values q vᵢ were previously programmed to climb to that answer
by repeated squaring. We can prescribe them independently for all
seven indices 0,…,6. A command at j has one of two forms, with
B chosen independently as H or K.

| Command | Result on q vⱼ |
| --- | --- |
| give(m,B), m≥0 | [m]B |
| use(B) | B vⱼ |

## Evaluate a proposed table

A tag is unknown, a value vᵢ, a guard K vᵢ or a padded primitive [m]B.
The two kinds of indices i and m are natural numbers. Start each leaf
at v₀. Evaluate a fork from its two tags in the following order.

* A guard discards its input. A padded primitive with m>0 loses one
  layer, even on an unknown input.
* At m=0, H on vⱼ returns vⱼ₊₁ and K on vⱼ returns K vⱼ. K on a
  padded primitive adds a layer.
* For vᵢ on vⱼ require j≤6. The left term first produces q vⱼ,
  then supplies 3i operands in triples R[vⱼ],vₖ,vⱼ for k=0,…,i−1.
  A use command works at i=0, returning B vⱼ. For give(m,B),
  if m≥3i the result is [m−3i]B. If m+1=3i the result is B vⱼ.
  If m+2=3i and B=K, the penultimate selection gives vᵢ₋₁.
* Every unspecified case returns unknown. Subsequent erasure may
  still recover a known result.

Accept exactly a root guard K v₆. [SingleSignalEval.sound](../formal/FrontierResearch/SingleSignalEval.lean)
interprets each tag as a β equation on the actual term. Unknown has
no requirement. Induction on the tree proves the desired return.
The argument works with arbitrary left indices. The limit six is
only on a right index at a command lookup.

## Realizing a chosen table with one pure program

Use [the same decoder](../formal/FrontierResearch/SingleBeaconPlain.lean)
and six fixed controls. For a nonleaf R=z B₁ … Bₗ define its weight h
as l when B₁=z and l+10+weight(B₁) otherwise. Give z weight zero.
At the initial appender J of width eleven, J J gives [h+53]K.
Of the h−1 further erasures, l−1 come from the rest of the left spine.
If B₁ is a nonleaf there are eleven more from J on B₁[J], together
with the erasures of that child. Thus R[J] gives [54]K. The
[weight proof](../formal/FrontierResearch/SingleSignalWeight.lean)
allows the padded calculation on each smaller subtree.

Use s=2h+200, k=s+7, d=h+53 and f=h+123 in the previous table.
Only the response of R on J is needed because the fourth padded
control of the even-height construction is absent. Program the
responses at j=s−3i, for 0≤i≤6. Store [k−j−2+m]B for give(m,B),
or [k−j−3]B for use(B). In the second case B receives just vᵢ.
The q J calculation and all six control selections are unchanged.
The gap from 53 to d+1 is h+1. This is 3, 4 or at least 6 for all
h≥2 except h=4. In that case extend the appender C from 42 to 51
by three steps of three, then use W(C,A(v)). On x this appends
v,C x,x to the operands from C x. The value v occupies 53 and
the next extension starts at 54, so four more reach 58.
[SingleSignalGap.repair](../formal/FrontierResearch/SingleSignalGap.lean)
checks this boundary. The weights below two correspond only to
z and z z, neither of which can return guard six.

[SingleSignalProgram.install](../formal/FrontierResearch/SingleSignalProgram.lean)
uses one L independent of the data. After the return, the controls
take v₆ back to q and the last application returns a twice-padded
decoder. The nine stages then give D F X X =β F for pure D, as
before. [SingleSignalTest.complete](../formal/FrontierResearch/SingleSignalTest.lean)
uses the bare-head lemma and the exact criterion. The whole argument
works without η.

## How much search is needed?

Count a value vᵢ at index i, a guard K vᵢ at i+1 and all other tags
at zero. For child indices a,b the resulting index is at most
max(a−1,b+1). Thus it is bounded by δ, the maximum of right turns
minus left turns on a path to a leaf. On an m-leaf subtree δ<m.
The search rejects δ<7 immediately. At eight or fewer leaves
only the seven-edge right comb can succeed, and it does. Use H at
the first six positions and K at the last, all with use commands.
See [the sharp path bound](../formal/FrontierResearch/SingleSignalPath.lean).

**Truncating every give parameter at 4N preserves acceptance.**
Induct on subtrees. The old and new evaluations either agree or both
are padded primitives with at least N+1−m layers on an m-leaf subtree.
Indeed a first discrepancy inside a state product spends at most 3N
of the 4N available layers. A differing padded operator can lose one
layer at the parent. A differing padded argument is ignored, becomes
unknown on both sides, or gets an extra layer from K. At the root
neither differing result is a guard. The [cap proof](../formal/FrontierResearch/SingleSignalCap.lean)
compares the two evaluations directly.

At most (8N+4)⁷ tables suffice, each evaluated on the tree once.
This is an ordinary polynomial bound in the literal input size,
counting elementary tag operations. The formal result concerns the
finite search, without a runtime estimate. In particular enumeration
can still be very expensive. [SingleSignalExamples.exactly](../formal/FrontierResearch/SingleSignalExamples.lean)
proves that the search succeeds exactly when some table yields the
root tag, without a separate weight hypothesis.

### No sublinear uniform cap

Let P be the six-edge right comb, with seven leaves. For any list
A₁,…,Aₙ of arbitrary blocks the following R works.

    (z z) P A₁ … Aₙ P

Take use(H) at indices 0,…,5 and give(n+3,K) at index 6.
Then P gives v₆, the first application to P yields [n]K, and all
n blocks disappear before K acts on the last P. This also covers
the empty list.

Let all Aᵢ now be (z z) (z z), and take n≥2. The last P must
be v₆ because no other operand can produce the final guard six.
This forces all six use(H) commands from the inside out. Each Aᵢ
now yields unknown. Two successive unknown operands kill any
unpadded value or guard. To return K v₆ on the last input, exactly
[n]K is therefore required before the unknowns. The first three
operands supplied by v₁ on v₆ force give(n+3,K).
[SingleSignalLinear.threshold](../formal/FrontierResearch/SingleSignalLinear.lean)
proves that a bounded search succeeds exactly at caps at least n+3
on these 4n+16 leaves. This is a lower bound on padding for these
tables only.

### What the search misses

Under squaring, any surviving value or guard has index of the same
parity as the height. A state can rise, fall or acquire a guard.
A guard disappears on the next square. A padded primitive or an
unknown cannot become a value or guard again by squaring. Thus
guard six needs an odd height. Its index is seven, so the height
is at least seven. The earlier square program gives every such odd
height. [SingleSignalPerfect.even](../formal/FrontierResearch/SingleSignalPerfect.lean)
proves that every even height at least eight fails this search yet
forms a basis.

## Combine positive and negative tests

For U a b z → b P[z] R[z] (a z) z use
[SingleSignalSlice.classify](../formal/FrontierResearch/SingleSignalSlice.lean).
First apply [the leading-block exclusion](2026-12-14-single-activation.md).
Also reject if δ(P)≤3 and δ(R)≤2 by the ordinary offset test.
For a remaining nonleaf P report unknown. At P=z, accept any perfect
R of height ≥7. For a nonperfect R use the search above. Any residual
case is unknown. The proof checks every definite answer.

| P=Fᵢ, R=F_h | Lean classifier |
| --- | --- |
| i>0 or h≤2 | Nonbasis |
| i=0, h≥7 | Basis |
| i=0, h=3,4,5,6 | Unknown |

Separate ordinary proofs and raw checks supply positive witnesses at
[height four](2026-12-14-single-height-four.md), [height five](2026-12-14-single-five.md) and [height six](2026-12-14-single-six.md).
The general [one-repeat decision question](../research/questions/Q004.md)
remains open.

## Independent checks

Run `python3.12 -B notes/2026-12-14-single-signal.py`.
The [Python control](2026-12-14-single-signal.py) implements the tag
test and a separate literal U,K head evaluator. The
[output](../results/single-signal.txt) includes all 626 trees through
eight leaves with all 128 use-only tables, three complete cap-zero
searches, nine positive raw probes, two repaired weight-four examples
among them, and negative controls on candidate programs. A rejected
program gives no exclusion. The line called short uses C₀=z,
Cᵢ₊₁=(z z) Cᵢ and R=(z C₁) C₆. Its first command gives H and
the second gives K. No step depends on enumerating programs up to
the sizes of the successful literal probes.
