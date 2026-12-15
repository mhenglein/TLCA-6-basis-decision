# The last unary head must be U

15 December 2026 · [C085](../../research/claims/C085.md) · [setup](README.md)
· [proof plan](tail-route.md) · [formal conclusion](../../formal/FrontierResearch/SingleLinked1215Constant.lean).

Use K a b → a and U a b z → b (a z) (z (z z)). Write Q(t)=t t
and R(t)=t Q(t). A pass gains the number of operands it removes
on the way to its selected copy. A maximal pass gains one, a
neutral pass gains zero. The activation afterwards must come
from the selected subject and end at bare X. The cost is the
number of grouped head contractions.

**Result.** A positive linked pair requires all the following
data, now with a restriction on activation times.

* For some N there is no positive event or ordinary encounter
  costing less than N. An ordinary encounter is a neutral walk
  through R(p) into p followed immediately by a peak from p
  and an activation. A peak certifies a gain of one, as in
  [the comparison](comparison.md).
* There is an activated neutral self pass of x costing less than
  N, with R(x) live and R(x) ≥ Q(x). Here p ≥ q means that for
  each activation of p on any list there is one of q on some
  list at no greater cost. The strict sign requires lower cost.
* For some guarded t there is a [Corner](contact.md) with bottom
  **the very same x** and y reducing to **U x**. At this contact
  R(t) passes maximally into Q(t), then pushes t to enter the
  left copy. Use the `Shift` conditions, including the earlier
  walk on Q(t). The walk and the Corner together cost less than N
  before the activation at x. Moreover **R(x) ≥ Q(t)**.

The exact test is `AvoidU`. The self pass and the contact have
individual strict bounds. Their sum need not be less than N.
Their lists need not coincide. `byFastU` and `closedByFastU`
would exclude the linked event and then completeness for closed
β without η if this test were proved. We do not yet know that it
holds. The case y reducing to K x can occur without the comparison
required here. Section 4 gives a measured example.

## 1. An extra peak is impossible

Keep the bottom x of a band and its output list D throughout
[the pending calculations](contact.md). The new predicate
`Extra N` requires an additional peak from x on D and a
continuing activation. Count this peak in the strict bound,
leaving only the final activation uncharged.
See [Prefix](../../formal/FrontierResearch/SingleLinked1215Prefix.lean),
[Pulse](../../formal/FrontierResearch/SingleLinked1215Pulse.lean) and
[Corner](../../formal/FrontierResearch/SingleLinked1215Corner.lean).

First observe that any contact with a nonempty recorded list
can be shortened to one with an extra peak at no greater cost.
Truncate the band after retaining any proper prefix of the
recorded list. The first removed peak is the extra one. For
an applied argument retain that argument before the prefix.
For a prepaid peak keep that peak. This gives `cutPending`.

Assume a cheapest extra contact under the first bullet above.
The additional peak has positive cost, so there is no cheaper
extra contact even if we allow the entire cost *before* that
peak. Truncation supplies an empty recorded list at this smaller
budget. More precisely, if the original list were nonempty,
truncation would give an extra contact strictly cheaper than
the one chosen. The original walk is also cheapest among walks
ending at its exact output, since the same pending calculation
and extra peak could follow any shorter one.

Here is the change needed in the pulse argument of
[the earlier proof](contact.md). It needs only the exclusion of
earlier **extra** contacts. In the proof of `paidPrefix`, the
last lift consists of a peak from p to R(y), followed by a neutral
walk into y. A nonempty recorded list would give the forbidden
extra contact by truncation. Thus the list is empty. For the
required implication suppose a pulse is given at y. This makes y
guarded. Shift the walk to get a maximal pass by y on Q(y).
It supplies a peak from R(y) to Q(y) followed by activation, at
most at the cost of the walk. Compose the two peaks at the first
operand of p. This gives an ordinary peak and hence a pulse.
All other cases preserve the same bottom x and list D whenever
they return an exceptional pulse. The erasure argument on a
blocked operand uses this same improved lemma.

An ordinary pulse at the contact would give a cheaper ordinary
encounter. The exceptional argument needs only the absence of a
cheaper walk **ending on this list** for its exit step. It
therefore gives a Corner, by `cornerOf`. In that Corner t passes
y z maximally, then a peak runs from y on z,S to x on D.
Join the latter peak to the extra peak at x. This gives a peak
on y z on exactly the output S of the maximal pass by t. The
total cost here is strictly below N by `cornerTest`. Thus
`plainOnPeak` forces t to be dead. Its pending calculation
activates it, a contradiction. This proves `noExtended`.
In particular the live neutral operator lemma `stretch` of
[the ordinary cases](regular.md) needs no general exclusion
of earlier contacts.

## 2. A comparison at the lift

In the remaining use of contacts, follow a neutral self pass
with subject x, clock R(x) ≥ Q(x) and live R(x).
In the pivot case use its indicated inner route to obtain the
self pass. Keep the comparison R(x) ≥ p for the whole current
application p. Every fold from p to q gives p ≥ q, so the
comparison survives the descent. This includes head steps
inside the spine and the recursive bare-U case.
See [Neutral](../../formal/FrontierResearch/SingleLinked1215Neutral.lean) and
[Recur](../../formal/FrontierResearch/SingleLinked1215Recur.lean).

In `cancelPrefix` only the last lift needs attention. Its peak
goes from p to R(t) on z,L,w,E, with w blocked. Next a neutral
walk into t meets a pending calculation ending at x.
The nonempty L case is impossible by section 1. With L empty,
the pulse on t gives a guard. Shift the walk, then compose the
peak from p with the peak on R(t) supplied by that shift. We
now have a peak from p z to Q(t) starting with w. The wall test
gives a fold from p z w to Q(t), as the whole application is
clear. Hence R(x) ≥ Q(t). The restriction to contacts with this
comparison is expressed in `Calm` and `Shield`.

Choose a cheapest walk into t ending at the same output. This
choice leaves the comparison unchanged. The calculation from
that output still has the very same bottom and list. Section 1
and the ordinary encounter exclusion give the exceptional exit
and Corner, now without any assumption of a further peak.
The argument is implemented by descent on the walk cost in
`needFastU`. This avoids assuming that a least walk is
computable.

## 3. Why the constant head is too late

[Constant](../../formal/FrontierResearch/SingleLinked1215Constant.lean).

Write V=v t with v reducing to U y. The journey in the Corner
and the earlier walk on Q(t) give a fold from Q(t) to
U v R(y) t by the maximal receiver argument. The next step gives
R(y) V R(t). Since R(y) passes V neutrally with activation,
R(y) V ≥ V. Also R(t) ≥ Q(t) by the shift. Therefore Q(t) > V.
Indeed, for an activation of Q(t) use the fold and take the
next step. If activation comes from R(y) V, use the comparison
just obtained. If it comes from R(t), it supplies a strictly
cheaper activation of Q(t) and we repeat by induction on cost.
This is `bypassTriple`.

Suppose y reduces to K x. The maximal pass by t on y z in the
Corner prepares to a maximal one on x with activation. As t is
guarded, this gives t x > R(x). Further, every activation of
U y t comes from one of its two slots. In either case, if u is
the external operand, the grouped contraction supplies a strictly
cheaper activation of t (y u) with R(u) pushed. The activation
is internal to t (y u). This last condition matters since
R(u) may itself contain X. Prepare y u to x. Thus

    Q(t) > v t ≥ U y t > t x > R(x).

This contradicts R(x) ≥ Q(t) and liveness. Hence only y reducing
to U x remains. The two ordinary exclusions apply with
`Shield` in place of the general contact hypothesis. This proves
the stated necessary conditions.

## 4. A zero-gain example

Use the [C085 table](../2026-12-14-single-event.py) with its
original seed construction, replacing the four slot depths by
3, 18, 17, 14. A depth of n means n applications of K around
K. Call the result x. Put y=K x, v=U y, t=U v R(y), z=R(t) and
let D consist solely of K at depth 7.

The [marked evaluator](controls.py) finds the following passes.
Each row stops before inspecting the selected copy.

| Operator | Operand | Initial list | Final list | Contractions |
| --- | --- | --- | --- | ---: |
| t | Q(t) | F,D | D | 5,568 |
| R(y) | v t | z,D | z,D | 406 |
| t | y z | R(z),D | D | 339 |

Push t into the middle copy after the first row. One U step
leads to the second row. Another U step leads to the third.
One K step then reaches x on D. It activates in 32 steps.
The evaluator uses a fresh tag in each pass, expanding earlier
exposures without that tag. It carries the entire state across
the two U steps and the K step. The checked stack lengths at
the square and the middle copy are 1 and 2. As a cross-check
the original tagged evaluator returns `!M/1/2`, ending at bare
X in 6,348 steps. This label records the position and heights.
It does not distinguish repeated exposures at equal heights.
The pass into Q(t) gains one and the push loses one. This is
a measured check of the contact pattern. No minimality or
positive event is claimed. The [output](../../results/linked-controls.txt)
is reproduced by the [scoped check](verify.py).
