# A basis at height six with one leading leaf

Let F₀[z] = z, Fᵢ₊₁[z] = Fᵢ[z] Fᵢ[z] and R = F₆. The pair

    K a b   → a
    U a b z → b z R[z] (a z) z

is a basis under [closed β](../research/problem.md). In particular z occurs
67 times. This is an ordinary proof for this one order and this one tree.
A [literal check](2026-12-14-single-six.py) of the projection is separate
from the proof. The general [criterion](../research/claims/C045.md) is
formalized in Lean. The height-six construction below is not.

At height six we use five states after the initial term. Five are
insufficient for the direct descent of the longer construction in the
[route](2026-12-14-single-route.md). Instead one table starts the next
one. A single control must finish a first descent and begin a second.
The equation R[[6]r] → r makes both actions possible.

## The program

Application associates to the left. Write [j]t for j nested applications
of K to t, so [0]t = t. Arrows in the ordinary argument allow multiple
steps and reduction in arguments. Define

    W(f,g) = U f ([2]g)        W(f,g) z → g (f z) z
    A(v)   = U (K v) K         A(v) z   → z v z
    H      = W(K,U)            H v      → U (K v) v
    p      = U K (K K)         p v      → R[v] v.

Write send([],g) = g and send(f::l,g) = W(f,send(l,g)).
Starting at a₀ let aᵢ = fᵢ aᵢ₋₁ for a list of stages f₁,…,fₙ.
Then send applied to a₀ gives g aₙ aₙ₋₁ … a₀. This follows by
induction using W. For a closed L denote by S(m,L) the list of m
copies of K followed by U,K,K,U L. Its output on t is W(L,U ([m]t)).

For any T put v₀ = T and vᵢ₊₁ = H vᵢ. Then

    vᵢ z → T z B₀(z) … Bᵢ₋₁(z)       Bⱼ(z) = R[z], vⱼ, z

where each B denotes three operands. Require these six responses from T.

    T T  → H T
    T vᵢ → [3i−1]H       1 ≤ i ≤ 4
    T v₅ → [14]K

Thus vᵢ vᵢ → vᵢ₊₁ for 0 ≤ i < 5 and v₅ v₅ → K v₅. At positive i
the last of the 3i operands goes to H or K. Hence F₅[T] → v₅,
R[T] → K v₅ and p T → v₅. To descend one state, it suffices to have

    T c → [3i−2]K        implying vᵢ c → vᵢ₋₁      1 ≤ i ≤ 5.

Indeed K selects the penultimate operand and drops the last.

Fix closed L₀,L,M, constructed below. For arbitrary x write

    r = W(L₀,U x)       q = W(L,U ([7]r))       Q = W(M,U ([3]q)).

The controls c₁,…,c₁₀ are the intermediate values of S(7,L) on r,
omitting input and output. Thus cᵢ = [i]r up to 7, followed by U ([7]r)
and its first two K paddings. Likewise e₁,…,e₆ come from S(3,M) on q.
Use the six responses above separately at T = q and T = Q.
The other required responses are

| Input | Output of Q |
| --- | --- |
| e₁ | p |
| e₂, e₃, e₄, e₅, e₆ | [1]K, [4]K, [7]K, [10]K, [13]K respectively |

| Input | Output of q |
| --- | --- |
| r | [9]K |
| c₁ | [6]r |
| c₂, c₃, c₄, c₅ | [1]K, [4]K, [7]K, [10]K respectively |
| c₆, c₇, c₈, c₉, c₁₀ | [1]K, [4]K, [7]K, [10]K, [13]K respectively |

Now G = send(S(3,M),p) gives

    G q → p Q e₆ … e₁ q → Q e₁ q → p q → v₅

where henceforth the vᵢ refer to q. The outer five states consumed
e₆ through e₂. The inner states can consume c₁₀ through c₆ in order,
returning q. They can also consume c₆ through c₂, returning q.
Only the first step of this second descent needs explanation.

On c₆ the first triple reduces v₁ c₆ to q. Consequently

    v₅ c₆ → q B₁(c₆) … B₄(c₆)
           → q r v₁ c₆ B₂(c₆) B₃(c₆) B₄(c₆)
           → v₄.

The second line uses R[c₆] = F₆[[6]r] → r. The value [9]K from q r
receives eleven operands, with v₄ penultimate. This proves both uses
of c₆ with exactly the same program.

Split S(7,L) into consecutive lists l₁,l₂,l₃ of lengths 2,4,5. Write
++ for concatenation. Then

    E₁ = send(l₃,G)           E₁ c₆ → G q c₁₀ … c₆ → q
    E₂ = send(l₂++[E₁],G)     E₂ c₂ → G q c₆ … c₂  → q
    E  = send(l₁,E₂)          E r   → E₂ c₂ c₁ r → q c₁ r → [5]r.

Thus E erases five arbitrary operands on this r. To build the final
projection, put x = [5]f for a fresh f and split S(5,L₀) into lists
a,b of lengths 4,5. Take

    P = send(a++[send(b,E)],E)      D = W(P,A([25]K)).

The inner send on [4]f gives E r with five pending stage inputs, hence r.
The outer send on f does the same, giving P f → r. We arrange below
that r u → x u at u = [25]K. Thus

    D f → (P f) u (P f) f → r u r f → ([5]f) u r f → [2]f.

D is literally U with two operands, so it exposes a final lambda.
The body calculation at f applies under that binder and gives closed
β equality to λf.[2]f without η. Apply
[SingleCriterion.criterion](../formal/FrontierResearch/SingleCriterion.lean)
with flip true, leading blocks z,R[z], no extra inner blocks, first
trailing block z and empty remaining list. The depth is two.

## Constructing the three lists of operands

Count positions from zero. An appender C of width w sends z to z applied
to w operands. Start at A(J), of width two. Each extension adds the
following operands to C z.

| New appender | Extra operands |
| --- | --- |
| U (K v) C | R[z], v, z |
| W(C,U (K v)) | z, R[z], v, z |

Let Eleven(J) be A(J) extended three times by three with v = K.
For B fixed put L′ = W(U (K B),C) and T = W(L′,U y).
With u_z = U (K B) z one has L′ z → C u_z z. Hence T z starts with
z and these operands in order.

1. J, R[J], B, J, u_z.
2. All the extensions of C, evaluated at u_z.
3. z, z, R[z], y z, z.

The list has width k = s+7 where s = 3 plus the sum of the
extension lengths. A value v in an extension has index 3 plus the
sum through that extension. For L₀ use C = Eleven([212]K) extended
twice by four with v = K, and B = [134]K. This gives r width 27,
starting with [212]K, [206]K, [134]K. In particular r ([25]K)
selects its penultimate operand x ([25]K), dropping the last as required.

For q and Q use L and M respectively obtained as L′ with

    J = Eleven([d+21]K)       B = [f₀]K
    (d,f₀,s,k) = (59,129,212,219) for q and (269,339,638,645) for Q.

To return a prescribed t by a K selection at position j, store
[k−j−2]t there. K drops the following operand and the selected
value receives the remaining k−j−2. The three exceptions below give
the literal stored value instead. Use these positions in both tables.

* J J → [d]K because J applies [d+21]K to eleven operands, with ten
  more pending. Thus R[J] → [d−5]K. In T J the slot d+1 is selected.
  Prescribe [s−1]K there.
* In T vᵢ the value vᵢ J first supplies 3i more operands to T J
  before slot 1. This selects s−3i for 0 ≤ i ≤ 5. At i > 0
  prescribe the required padded H or K from the six responses.
  At i = 0 store the literal [k−s−3]H at s, giving H the last T.

The remaining positions are as follows.

| Table | Inputs | Positions |
| --- | --- | --- |
| q | r, c₁, c₂, c₃ | 176, 29, 105, 179 |
| q | c₄, c₅, c₆, c₇ | 159, 89, 137, 79 |
| q | c₈, c₉, c₁₀ | 42, 53, 129 |
| Q | e₁, e₂, e₃ | 47, 123, 55 |
| Q | e₄, e₅, e₆ | 252, 263, 339 |

At position 29 of q store the literal [219−29−4]K to select the
penultimate marker ([7]r) c₁ → [6]r. The last c₁ is discarded.
Also store the literal [98]K at position 7 of q. Otherwise prescribe
the outputs in the two earlier tables. All gaps starting from 3 are
3, 4 or at least 6. Fill each gap by threes and fours with the
programmed value at its last extension, using K elsewhere. In
particular the first extension for q is a four.

Here are checks of the positions. A value [n]K before slot i selects
position i+n.

* In q r and q c₃, r J → [212−11−26]K before slot 1 and 4 respectively.
  For c₁ and c₂, r R[J] → [54−27]K before slot 2 and r B → [129−27]K
  before slot 3.
* For z = c₄ or c₅, r u_z begins by applying u_z to [212]K.
  This gives z four operands. In the first case r now receives
  the final 26 decoder slots, starting with [206]K. This gives
  [206−27−25]K before slot 5. In the second case r receives the final
  25 starting with [134]K, giving [134−27−24]K before slot 6.
* For z = c₆ we need r R[u_z] at slot 6. Here u_z u_z → [2]r,
  so R[u_z] → F₃[r]. Also r r → [212−27−26]K, hence F₃[r] → [157]K.
  This gives [157−27]K before slot 7. For c₇, r ([98]K)
  gives [98−27]K before slot 8.
* For the first three controls of Q, write J⁺,B⁺ for its J,B.
  The widths of J⁺ and J are both eleven, so J⁺ J → [269]K.
  Thus q R[J⁺], q B⁺ and q J⁺ give [264−219]K, [339−219]K and
  [269−218]K before slots 2, 3 and 4 respectively.
* In either table the last three controls are U y with zero, one
  and two K layers. At zero, J R[J] receives three extra operands
  before slot 2. At one, R[J] receives four before slot 3. At two,
  B receives four before slot 4. Hence the indices are d−17, d−6, f₀.

## Evidence and limits

Run `python3 -B notes/2026-12-14-single-six.py` at the repository root.
The [output](../results/single-six.txt) includes SHA-256 hashes for the
script and the literal D in prefix order with `*` for application.
Development used Python 3.13.13, base `1b02b75ab55505d68a70648be120c12aa8aa061e`
and no random choices. The 26,430 leaves of D are all K or U.

The checker builds grouped head paths by composing earlier results.
It charges all repeated uses. A separate operand stack replays every
row, allowing only K, U with the literal 64-leaf block, and previously
checked paths on the left spine. It checked 115,407 rows. The table
comparisons can inspect matching K arguments. The projection probes
require literal endpoints on the head path. D F X X reaches bare F,
exactly the [C045 test](../formal/FrontierResearch/SingleProbe.lean).
D F X Y Z reaches F Z with distinct inert names. Each uses
3,167,687,784,685 grouped contractions. The limits are 220,000 terms,
8,192 pending evaluation frames and 128 stack operations per checked
row. A limit would leave the calculation unknown.

The preliminary count of four erasures missed the dropped slot at
position 29's second selection. Five erasures allow the 4+5 split
above. A first decoder check supplied one extra filler and correctly
left that operand on F. After the five erasures and the selector,
[4]F needs exactly four more inputs. The corrected probe reaches F Z.

This leaves [the general decision question](../research/questions/Q004.md)
open. A [shorter descent](2026-12-14-single-five.md) also works at
height five. Its overlap calculation leaves a different problem at
height four.
