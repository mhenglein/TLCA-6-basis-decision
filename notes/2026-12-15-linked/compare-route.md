# A common receiver with two duties

15 December 2026 · [composition route](peak-route.md) ·
[erasure route](erase-route.md).

For a Junction follow the guarded term on its square with positive gain
and, in parallel, the term applied to itself. For a left exit use the
maximal continuation on the first term. For a right exit follow a
pass losing one. The latter cannot use the terminal block, since a
nonnegative prefix contradicts the clock and a negative one exposes
a smaller encounter. At an inner branch exclude gain one through the
first child by the same smaller encounter. Exclude gain zero because
the other pass would be nonnegative, so the inherited clock would
force an unguarded child. Check the strict budget at every descent.

At the first terminal choice on the square, compare b (a t) and
b (a (Q t)). On the first side test whether the maximal pass on a t
forces unconditional erasure. On the second the same b, given the
other operand, must pass R(Q(t)) maximally. An arbitrary change inside
a t is not justified. On the Flat alternative retain the possibility
that the one unit of defect lies at that receiver. Use strict clock
or actual wall witnesses only where available.
