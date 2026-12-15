# A basis at height four with one leading leaf

Put F₀[z] = z, Fᵢ₊₁[z] = Fᵢ[z] Fᵢ[z] and R = F₄. Under
[closed β](../research/problem.md) the following pair is a basis.

    K a b   → a
    U a b z → b z R[z] (a z) z

There are 19 copies of z. This ordinary proof uses two lists of
four states, each with three transitions. We change lists because the
first repeated control c₉ = U y has a nonterminating R[c₉].
The new list lets that control restart a descent without inspecting
R[c₉]. Further down, two controls have to give different answers
at different stages. A small third table distinguishes the stages.

## Two state lists

Use the notation and elementary identities of the
[height-six construction](2026-12-14-single-six.md), now with R = F₄.
In particular [j]t means j nested applications of K to t. Use
ordinary reductions with congruence. The following definitions recall
all the program operations.

    W(f,g) = U f ([2]g)       W(f,g) z → g (f z) z
    A(v)   = U (K v) K        A(v) z   → z v z
    H      = W(K,U)           H v      → U (K v) v
    p      = U K (K K)        p v      → R[v] v

Write send([],g) = g and send(f::l,g) = W(f,send(l,g)). It sends
the output of the stages to g followed by the stage inputs in reverse
order. Let S(m,L) consist of m copies of K followed by U,K,K,U L.
Its output on t is W(L,U ([m]t)).

The pure terms L₀,L,B,T below contain just K,U. Define, for arbitrary x,

    r = W(L₀,U x)        y = [8]r
    q = W(L,U y)         q′ = U B q
    v₀ = q               w₀ = q′
    vᵢ₊₁ = H vᵢ          wᵢ₊₁ = H wᵢ.

Let c₀ = r. The stages S(8,L) on r successively give c₁,…,c₁₁,q.
Thus cᵢ = [i]r up to i = 8 and c₉,c₁₀,c₁₁ are U y with zero, one
and two K layers. The following responses, justified below, suffice.

| Argument | Value under q |
| --- | --- |
| q, v₁, v₂, v₃ | H q, [2]H, [5]H, [8]K |
| K v₃ | [12]K |
| w₀, w₁, w₂, w₃ | [2]H, [5]H, [8]H, [11]K |
| r, F₂[r] | [6]K in both cases |
| c₁ | [7]r |
| c₂, c₄ | [3]T in both cases |
| c₃, c₅, c₇ | [7]K in all three cases |
| c₆, c₈ | [4]K in both cases |
| c₉, c₁₀, c₁₁ | [1]K, [4]K, [7]K |

Also require B c₉ → [4]K, T w₁ → [2]K and T r, T F₂[r] → K.
Write Vᵢ(z) for the three operands R[z], vᵢ, z and Wᵢ(z) for the
same with wᵢ. Then

    vᵢ z → q z V₀(z) … Vᵢ₋₁(z)
    wᵢ z → q′ z W₀(z) … Wᵢ₋₁(z)
    q′ z → q z R[z] (B z) z.

Thus q′ w₀,…,q′ w₃ give H w₀, [2]H, [5]H, [8]K. In either list
squaring moves up one state until the last square puts a K on state
three. In particular R[q] → K v₃ and R[q′] → K w₃. Therefore p q → v₃
and p q′ → w₃.

We can also start the second list at state two directly from q. Set
G = W(U B,p). Then G q → p q′ q → w₃ q. To see w₃ q → w₂,
abbreviate K v₃ by Z and expand

    w₃ q → q q Z (B q) q W₀(q) W₁(q) W₂(q)
         → q Z V₀(Z) (B q) q W₀(q) W₁(q) W₂(q).

The second line uses q q → v₁. The fourteen arguments after q Z
end in w₂,q, so [12]K selects w₂.

## The descents

In the first list v₃ c₁₁ c₁₀ c₉ → q by the penultimate selections.
Here lies the obstacle to reusing that same list. We have v₁ c₉ → q.
Thus v₃ c₉ starts by passing R[c₉] to q, which would require that
argument to activate. Indeed for a = U y and b = a a,

    b t → t R[t] R[R[t]] (y R[t]) R[t] (y t) t.

Consequently b b reaches b R[b] with more arguments and then R[b]
with more arguments. Since R[b] has b b as its left prefix, this
loops on every stack, and R[a] has the same prefix.

Use G instead. Now q′ c₉ → B c₉ → [4]K and q′ c₈ → [1]K.
Hence w₂ c₉ c₈ → q′. In the second list we next have

    w₃ c₈ c₇ c₆ → q′
    w₃ c₆ c₅ c₄ → q′
    w₃ c₄ c₃ c₂ → q′.

For the last two steps of each line use q′ c₇, q′ c₅, q′ c₃ → [4]K,
w₁ c₆ → q′ and w₁ c₄, w₁ c₂ → q′. The last pair follows because
q′ cⱼ → T for j = 4,2 and T R[cⱼ] → K, using R[c₄] → r and
R[c₂] → F₂[r].

For the first step at j = 8,6,4, put c = cⱼ. Since w₁ c → q′,

    w₃ c → q′ R[c] w₁ c R[c] w₂ c → w₂.

At 8 and 6 use R[c] → c₄ and c₂ respectively, followed by q′ R[c] → T
and T w₁ → [2]K. At 4 use q′ R[c] → [3]K directly. This verifies
both uses of T without requiring the same answer on its different inputs.

Split S(8,L) into consecutive lists of lengths 2,2,2,2,1,3. From
the right, send the last three stages to p. This gives a program
returning q on c₉. Append this program as one more stage to the
one-stage group and send to G. It returns q′ on c₈. For each of
the next three two-stage groups in reverse order, append the program
obtained so far as one more stage and send to p. These return q′ on
c₆, c₄ and c₂ respectively. Finally send the first two stages to this
last program, calling the result E. Thus

    E r → q′ c₁ r → ([7]r) R[c₁] (B c₁) c₁ r → [3]r.

Use these three erasures for S(5,L₀) on f with x = [5]f. Split it
into consecutive groups of lengths 2,2,2,3. Send the final group to E.
Then, again working from the right, append the preceding program
as one more stage to each remaining group and send to E. In each
case E receives r with exactly three pending stage inputs. Thus
the resulting P gives P f → r.

Let u = [25]K. We arrange r u → x u. Then

    D = W(P,A(u))        D f → (P f) u (P f) f → ([5]f) u r f → [2]f.

As D is U with two operands, its last binder is exposed. This equation
at a fresh f applies under that binder, giving closed β equality to
λf.[2]f. No η is used. Apply
[SingleCriterion.criterion](../formal/FrontierResearch/SingleCriterion.lean)
with flip true, leading blocks z,R[z], no extra inner blocks and just
the trailing block z.

## Realizing the tables

Start an appender C at A(J) and extend by U (K v) C or W(C,U (K v)).
On z these add R[z],v,z or z,R[z],v,z to the operands of C z.
Write Eleven(J) for A(J) extended three times by three with v = K.
Let L(C,b) = W(U (K b),C). It sends z to z with the list

    J, R[J], b, J, u_z,   the extensions evaluated at u_z,   z

where u_z = U (K b) z. The term W(L(C,b),U y) adds z,R[z],y z,z.
Index from zero. A programmed extension puts its v at 3 plus the
cumulative length of extensions so far. A prescribed output t from
a K selection at position j of a list of length k uses the literal
value [k−j−2]t there, since K drops the next slot. Unless specified
otherwise, fill gaps by threes and fours and put K at unused values.

For L₀ take b = [70]K, start at Eleven([132]K) and extend twice by
four with v = K. Thus r has width 27 with first slots [132]K, [128]K,
[70]K. Slot 25 is x z as required. In particular r r → [79]K since
r ([132]K) receives 26 more operands. Hence F₂[r] → [78]K.

Put J = Eleven([71]K), J′ = Eleven([73]K). Take B = L(C,K)
where C starts at A(J′) and is extended nine times by three with
v = K. Its width is 33. The following values will be useful.

* J J, J J′ → [50]K because eleven then ten operands go to [71]K.
  Hence R[J] → [47]K. Likewise R[J′] → [49]K.
* B J → [18]K by J J′ followed by 32 operands. In B c₉ the term
  U y receives J′ and R[J′]. The value [49]K receives eleven operands
  from J′, three from the U call and 31 more from B. This gives [4]K.

For both q and T start C at A(J). Set L = L(C,[66]K) using the
extensions specified below for q. Its q has width 118. Set
T = W(L(C,K),U K) with separate extensions for width 103.
The following are all the slots needed.

| Table | Positions | Prescribed outputs in order |
| --- | --- | --- |
| T | 16,78,96 | [2]K,K,K |
| q | 10,13,16,19 | [11]K,[8]H,[5]H,[2]H |
| q | 25,28,35,39,42,46,51 | [7]K,[7]K,[1]K,[4]K,[3]T,[4]K,[1]K |
| q | 59,66,78,81,93,96,99 | [4]K,[7]K,[6]K,[3]T,[109]K,[6]K,[7]K |
| q | 102,105,108,111 | [12]K,[8]K,[5]H,[2]H |

Also put the literal values [47]K, [92]K and [45]H at positions
7,22,70 of q respectively. Position 7 requires a four as the first
extension. From 46 reach 49 by an unused three, then use W(C,A(v)).
This adds v,C t,t on input t, putting v at 51 and the next starting
position at 52. All other gaps are 3, 4 or at least 6.

## Index checks

In q J the first application J J puts [50]K before position 1.
Hence slot 51 gives [1]K. To find q R[J], use R[J] → [47]K.
Slot 47 is u_z with z = [47]K. The selector drops slot 48.
Applied to slot 49, u_z gives z four arguments, leaving [43]K
before slot 50. Thus slot 93 gives [109]K.

* In q q, the result q J drops R[J], then K selects [66]K and
  discards slot 3. Slot 70 gives H the final q.
* In q v₁, v₁ J → q receives R[J], leaving [109]K before slot 2.
  For v₂ and v₃ a further three and six operands intervene.
  The positions are 111,108,105. In q (K v₃) the initial J is
  dropped. Now v₃ R[J] supplies nine arguments after q R[J],
  selecting slot 102.
* In q wᵢ, first q′ J → B J → [18]K. After 3i further operands
  this selects 19−3i. Similarly T w₁ selects 16. Both q r and
  T r use r J → [132−11−26]K before slot 1 and select 96.
  Both tables select 78 on F₂[r].

For q on c₁ through c₁₁ the positions are respectively

    22,42,99,81,25,59,28,39,35,46,66.

Indeed the first three use r R[J], r ([66]K) and r J before slots
2,3,4. The literal value at 22 selects the penultimate marker y c₁
and drops the last c₁. For z = c₄ or c₅ we need r u_z. On the first
slot of r, u_z gives z four operands. The 26 or 25 remaining slots
now give [128−27−25]K before slot 5 or [70−27−24]K before slot 6.

For z = c₆ we need r R[u_z]. We have u_z u_z → [2]r, so
R[u_z] → r r → [79]K. This gives [79−27]K before slot 7. At c₇
the literal [47]K gives [47−27]K before slot 8.

For z = c₈, r u_z uses four operands as for c₄ and skips four more
decoder slots. The remaining 22 begin at slot 5 of r with R[t],
where t = U (K ([70]K)) u_z. Since t t gives u_z four operands,
it gives z seven operands and reduces to [1]r. Thus R[t] → F₂[r]
and r R[t] followed by 21 more operands gives [78−27−21]K before
slot 9.

For c₉ the initial J R[J] receives three more operands before slot 2.
For c₁₀ and c₁₁ there are four extra operands on R[J] before slot 3
and four on [66]K before slot 4. This completes the table.

## Evidence and scope

Run `python3 -B notes/2026-12-14-single-height-four.py` at the repository root.
The [output](../results/single-height-four.txt) includes SHA-256 hashes of
the source and of D in prefix order with `*` for application. Development
used Python 3.13.13 with base `1b02b75ab55505d68a70648be120c12aa8aa061e`.
The checker needs no repository imports or randomness. The 11,418
leaves of D are all K and U.

The checker charges every use of a grouped head path. A stack replay
checked all 89,006 rows using only earlier checked paths on the left
spine and primitive contractions. It builds the 16-leaf block from a
level of sixteen leaves. The 28 table checks can compare inside matching
K arguments. The two full tests check literal head endpoints. D F X X
reaches bare F and D F X Y Z reaches F Z with distinct names in
215,183,824,869,946,540,926,685,595,089,270 grouped contractions each.
The first is exactly the [C045](../research/claims/C045.md) test.
Limits are 220,000 terms, 8,192 evaluator frames and 128 stack operations
per replay row. The construction itself has no Lean verification here.

An initial 46,312-leaf program exceeded 220,000 terms during a combined
run, leaving the full trace unknown in that run. Its projection alone
passed at a 420,000-term limit. The smaller tables above brought all
tests under the original limits. No failure of a bounded run is used
as an exclusion. A [selector change](2026-12-14-single-height-mixed.md)
allows an arbitrary subtree. The [height-three case](2026-12-14-single-height-three.md)
and the [general test](../research/questions/Q004.md) remain open.
