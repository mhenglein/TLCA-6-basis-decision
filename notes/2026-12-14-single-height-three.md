# Height three. A restriction on the height-four change of list

Ordinary partial argument. Keep the literal order U a b z → b z R[z]
(a z) z, with R = F₃. Use W, H, p, S, q, q′ from the [height-four
note](2026-12-14-single-height-four.md). This excludes a direct reuse of that recipe. The height-three
basis question itself remains open here.

## Why one encounter is enough at four and two are needed at three

Write a = U y, c = K a. The last three controls before the output
of S(m,L) are a,c,K c. Both R[a] and R[c] diverge at the head on
every stack. First set b = a a. Then

    b t → t R[t] R[R[t]] (y R[t]) R[t] (y t) t.

Hence b b reaches b R[b] with arguments and then R[b] with arguments.
This has b b on the left spine. For c set d = c c and b′ = d d.
The head step d → a makes b′ t reach t R[t] with additional arguments
in exactly the same way, unfolding the other d only when needed.
Thus R[c] = b′ b′ returns to b′ b′ on some stack. These loops use
deterministic grouped head steps. At height four the first descent
could consume all three of K c,c,a. At height three two states only
consume K c,c, so c must be used again, followed immediately by a.

Let P be an appender meaning P z reduces to z with a list of operands.
Then (H P) c reducing to P obstructs the next use of H(H P) c,
since the latter reduces to P R[c] (H P) c. The analogous statement
holds on a. No assumption on unselected operands is needed. More
generally if Pᵢ₊₁ = U Dᵢ Pᵢ and Pᵢ c reduces to P, then every
Pⱼ c with j>i reduces to P R[c] followed by operands and cannot
return an appender. This holds for arbitrary Dᵢ. An expression
with no weak head normal form cannot reduce or be β-convertible
to an appender, since applying both to a fresh variable would contradict
head standardization.

## A precise failed extension

Let q,q′ be appenders with first argument J a closed appender, i.e.
q′ z starts with z J and has any further operands. Assume

    q′ = U B q,       vᵢ = Hⁱ q,       wᵢ = Hⁱ q′,
    q q → H q,        R[q] → K v₂,    R[q′] → K w₂.

These are the height-three self tables abbreviated. Suppose the
initial v₂ (K c) c → q ends by v₁ c → q. Direct reuse of v₂ c
is blocked as above. The penultimate selection in the changed list
now gives only w₁. Indeed with Z=K v₂ and G=W(U B,p),

    G q → w₂ q
        → q Z R[Z] q Z (B q) q R[q] q′ q R[q] w₁ q.

There are eleven operands after q Z. The usual [9]K selects w₁.
That output cannot give the next two-argument descent with the old
selector scheme. More precisely let q′ c give [j]K or [j]H,
j≥0, and consider

    w₁ c a → (q′ c) R[c] q′ c a.

The possibilities for [j]K in order j=0,1,2,3,4 and above are a
looping R[c] with arguments, q′ a, c = K a, K a, and K with zero or more
K layers. Only q′ a could possibly be q′. If q′ a returns q′, then
w₂ a starts with q′ R[a] and is blocked on the next overlap.
For [j]H the corresponding outcomes are a looping R[c] with
arguments, w₁ c a again, H c a which forces R[a], H a, and H with
zero or more K layers. For the repeated call at j=1 assume literal
head selection of H q′ c a on that stack, so this is a genuine
head loop. The other cases need only ordinary reductions.

None of K a, padded K or padded H can be q′ since on a fresh z
they expose a lambda where q′ gives head z. For H a the first
operand of z is R[z], incompatible with the closed appender J.
Even a one-argument change returning q′ on c leaves the same c
at the next overlap and is blocked by the first paragraph.
For example the usual q c → [1]K gives q′ c → B c. Take a
width-w appender B beginning J′,R[J′],b with J′ = Eleven([e+21]K).
Then R[J′] → [e−2]K. The first three operands on c produce
R[J′] b R[b] (y b) b, with w−3 further operands. Thus B c gives
[e−w−3]K whenever e≥w+3. This includes the height-four choice
w=33,e=52, giving [16]K at height three.

These statements concern the specified descent and change, requiring
another ordinary descent after the change. They do not rule out
other starts, other receiving terms or controls with conditional
behavior beyond the two indicated responses.

## A separate count for any projection

On a path to a selected occurrence put +1 for a right edge and −1
for a left edge. Follow the actual ancestor of the bare f backwards
from any grouped path D f X X → f with D closed. Its initial weight
is −1 and its final weight zero. A K contraction preserves the
weight. In U the a route preserves it, the b route loses four,
the leading z route loses three, and the z in a z or in the last
position preserves it. The R route gains 1−2j where j is the number
of left edges inside the selected F₃. These are direct local path
differences, valid inside every context. Thus

    number of all-right R choices = 1 + 4B + 3L + Σ(2j−1)

where B and L count the b and leading z choices and the sum uses
only R choices with j>0. In particular even one b choice requires
five all-right choices. This necessary count gives no upper bound.

The next question is whether a changed list can start with two
effective states, or can transfer across both divergent overlaps
without its first level returning to the same appender.
