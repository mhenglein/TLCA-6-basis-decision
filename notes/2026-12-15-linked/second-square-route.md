# Compare the next square before it can return

15 December 2026 · [prior comparison](comparison.md) · [unary test](uniform-route.md).

Test the case where q = t t leads to U t b, with routes back to t
through b bounded by zero. This includes the measured endpoint
R(U t). The first positive pair in Flat supplies a cheaper neutral
walk through R(q) ending on the exact stack for q entering t with
no change of length.

First exclude the possibility of a cheaper gain-one self pass at
any input. Repeat the guarded self proof using the earlier encounter
exclusion in place of the guard. Hence the neutral walk through R(q)
has a nonnegative entry into Q(q) and an exit which pushes q or is
a pass losing at most one. The activation comparison forces Q(q) to
be earlier than R(t). But Q(q) reaches b (t q) R(q). A nonnegative
pass through b on t q therefore gives a clock contradiction.

On a pushed exit, use the zero route from q to t to see that b
must gain one on t q. On a self-pass exit inspect the U rule.
An inner passage with a negative receiver must be followed by a
gain-one pass through t on q. This and the continuing passage on t
would be a cheaper linked pair. A terminal with a negative prefix
leaves a cheaper neutral walk through R(q) with the same continuation.
Check budgets explicitly. Do not transfer a result about a head
path to a path under arguments or to a fold without proof.
