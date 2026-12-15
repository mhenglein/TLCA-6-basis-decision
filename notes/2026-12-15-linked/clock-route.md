# Which side of a reduct can still contain the selected copy?

15 December 2026 · [linked question](README.md) · [rank calculation](rank.md).

Try to strengthen the positional test by keeping the sum of the pass
costs on the route to a selected copy. A head contraction at nonnegative
gain should leave a route cheaper by exactly one, unless the route
already stopped. Check U with selection of each of the three arguments.
A route through the triple R(y) may be cut into a walk and the route
beyond the selected y if the target is neither R(y) nor Q(y). In a least
event every strictly cheaper walk gains at most zero. Test the zero case
with the seed, and avoid using this bound on the original linked walk.

Write q = t t. Compare the earliest internal activation for any operand
list to that of q. A proper head reduct of q can activate earlier than q.
By the clock part of C085 a nonnegative pass into a child cannot start
at such an early term if that child cannot activate earlier than q.
So a final argument built from q and R(t) and dead constructors costs
a unit on either choice, if it cannot compensate internally. Check the
number of preceding arguments still compatible with the gain on q.
The same rule need not apply to an arbitrary reduct of R(t).
