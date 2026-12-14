# The double construction at height five

Under [closed β](../research/problem.md), K together with

    U a b z → b z R[z] (a z) z,       R=F₅

is a basis. Here F₀=z and Fᵢ₊₁=Fᵢ Fᵢ. This is an ordinary argument
with a separate [literal checker](2026-12-14-single-five.py).
It shortens the [height-six construction](2026-12-14-single-six.md).
Use its notation for the stages S, the send operation and the terms
W,A,H,p. In particular [j]x is x under j layers of K. We have

    W(f,g) x → g (f x) x         A(v) x → x v x
    H x → U (K x) x              p x → R[x] x.

The two changes are to skip one control in the outer program and
to use control five twice inside. All terms in the program are built
from K and U. The equations allow β reduction in arguments.

## The two descents

Use pure L₀,L,M specified below. Put

    r = W(L₀,U x)      q = W(L,U ([5]r))      Q = W(M,U ([3]q)).

Write c₀,…,c₉ for the values obtained on r by S(5,L), including
c₀=r and c₉=q. This list of stages consists of five K's then U,K,K,U L.
In particular cᵢ=[i]r for i≤5. Similarly the intermediate values of
S(3,M) on q are e₁,…,e₆.

For T equal to q or Q put v₀=T, vᵢ₊₁=H vᵢ. Program

    T T → H T,      T vᵢ → [3i−1]H   for 1≤i≤3,      T v₄ → [11]K.

Then vᵢ z reduces to T z followed by i triples Bⱼ(z) of operands
R[z],vⱼ,z with j=0,…,i−1. Squaring vᵢ gives vᵢ₊₁ through i=3,
then squaring v₄ gives K v₄. Hence p T → v₄. A response
T z → [3i−2]K gives vᵢ z → vᵢ₋₁ by choosing the penultimate slot.

The outer program G=send(S(3,M),p) gives p Q e₆ … e₁ q on q.
Program Q eᵢ → [3(i−2)−2]K for i=3,…,6. This consumes e₆ through
e₃, returning Q. Set Q e₂ → K p. This drops e₁, leaving p q.
Thus G q → v₄ for the **inner** states of q.

| Input to q | Prescribed response | Selected index |
| --- | --- | --- |
| r | [6]K | 176 |
| c₁ | [4]r | 29 |
| c₂, c₃, c₄ | [1]K, [4]K, [7]K | 105, 179, 160 |
| c₅, c₆, c₇, c₈ | [1]K, [4]K, [7]K, [10]K | 89, 42, 53, 129 |

Now G q c₈ c₇ c₆ c₅ → q. There is a second descent
G q c₅ c₄ c₃ c₂ → q. For its first step use

    v₄ c₅ → q B₁(c₅) B₂(c₅) B₃(c₅)
           → q r v₁ c₅ B₂(c₅) B₃(c₅) → v₃.

Indeed v₁ c₅ → q, R[c₅] → r and q r gives [6]K with eight
operands pending. The last two are v₃,c₅.

Split S(5,L) into lists a,b,c of lengths 2,3,4. Set

    E₁ = send(c,G)                E₁ c₅ → G q c₈ c₇ c₆ c₅ → q
    E₂ = send(b++[E₁],G)         E₂ c₂ → G q c₅ c₄ c₃ c₂ → q
    E  = send(a,E₂)               E r → q c₁ r → [3]r.

For x=[5]f, use S(5,L₀) on f. Group the final three stages as
send(last three,E), then prepend two at a time, replacing the current
P by send(two++[P],E). Each E r drops the three pending arguments,
so the final P f reduces to r. The decoder r u → x u at u=[25]K
gives D=W(P,A(u)) with D f → r u r f → [2]f. In particular the
closed program D satisfies D F X X =β F for distinct inert F,X.
Apply [SingleCriterion.trace](../formal/FrontierResearch/SingleCriterion.lean)
as in the [tall construction](2026-12-14-single-beacon.md). No η is used.

## Positions and checks

Use the same [appender operations](2026-12-14-single-six.md) but
substitute F₅ at every U. Keep L₀ with width-27 decoder r, its
first three slots [212]K, [207]K, [134]K. Using zero-based positions
make the following tables.

| Term | d | f₀ | s | k |
| --- | ---: | ---: | ---: | ---: |
| q | 58 | 129 | 212 | 219 |
| Q | 269 | 339 | 638 | 645 |

Write J=Eleven([d+21]K) and B=[f₀]K locally in each table. The
first five slots on z are J,R[J],B,J,U (K B) z. The last two are
the marker applied to z and z. Prescribe a response w at j by
storing [k−j−2]w. J J → [d]K, so R[J] → [d−4]K. Prescribe
[s−1]K at d+1. This handles T J and selects s−3i for T vᵢ.
For i>0 prescribe the response above. At i=0 store [k−s−3]H so
H receives the last argument.

The positions for q are in the earlier table. Store [219−29−4]K
at position 29 to select the penultimate marker ([5]r) c₁ → [4]r.
Force the first extension to be of length four by placing K at 7.
All other positions use the ordinary response convention. For c₄
the index is 5+207−27−25=160. For c₅ at slot five, r receives
U (K B) c₅. Its call on [212]K gives [1]r, which discards [207]K
and sends r to [134]K. The resulting index is 6+134−27−24=89.
The other inner indices follow as at height six since d−4=54.

For Q prescribe the e₂,…,e₆ responses at 123,55,253,264,339.
The first two calculations give 3+339−219 and 4+269−218.
For the last three, R[J] now gives [265]K. J applied to this term
consumes eleven layers. Thus the indices are 2+265−11−3, 3+265−4
and 4+339−4 respectively. All required gaps are 3, 4 or at least 6.
This constructs L₀,L,M with no collisions. The outer program needs
no response to e₁.

Run `python3.12 -B notes/2026-12-14-single-five.py`. The checker keeps
the two evaluators from the height-six check with five squarings in
the first and 32 explicit leaves in the independent stack replay.
It checks all 24 required table responses and the 45,582-leaf pure
program. Both the literal probe and D F X Y Z → F Z take
19,910,109,464,840,830 grouped steps, counting unshared uses.
The [log](../results/single-five.txt) includes the program hash and
the replay of 172,913 rows. A cap hit would leave the result unknown.
The height-five program itself has no Lean proof in this revision.

The overlap uses c₅=[5]r. Repeating this shortening unchanged at
height four would put the overlap at U applied to the marker, where
the argument R[cᵢ] → r is unavailable. A [second list of states](2026-12-14-single-height-four.md) resolves that case.
