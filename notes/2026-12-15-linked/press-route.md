# What happens to a final argument which cannot be used?

15 December 2026 · [preceding route](peak-route.md) · [loop test](second.md).

Let y be the term in a Junction or Flat certificate. Its square is live
and so cannot be sealed. In both cases μ(Q(y)) ≤ μ(R(y)). Investigate a
maximal certificate whose first supplied argument lies in Wall(y).
Apply the certificate to that argument without using the remaining
list. Test whether its result is in Wall(y), reaches its target exactly,
or requires a neutral walk on the target ending at the same list.
Allow an argument to be returned to by a head path. Preserve the
positive cost of a step or of an outer certificate when using the
no-earlier-encounter hypothesis.

In the Junction case Q(y) enters the chosen y with one extra argument.
For right entry test the terminal case. A nonnegative receiving pass
would contradict the clock, and a loss would require an earlier neutral
walk to y. Treat left entry using the exact maximal continuation.
If both cases require a maximal receiver on the argument headed by the
first component of y, test the preceding result with R(y) as the wall.
Do not assume that every operand of the application is slow.
