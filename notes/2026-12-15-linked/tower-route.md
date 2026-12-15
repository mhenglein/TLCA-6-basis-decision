# Where must the first maximum come from?

15 December 2026 · [linked-pass assignment](../../research/claims/C085.md)
· [previous route](loop-route.md).

Take an event with least cost i+j. An active pass at that cost
or below gains at most one. A walk in the terminal triple of strictly
smaller cost gains at most zero. Classify a gain-one pass through a live
operator. At a partial U either the terminal triple supplies a neutral
walk to the argument, or both inner passes are maximal. In the second
case at least one operator is live. Follow the live one. Following the
receiver adds one maximal pass to a chain on the way back to the original
argument. Following the first operator does not. Require every junction
to carry the actual stack and a strict cost bound.

Apply this to a positive linked pair, starting with a positive second
pass if there is one. In that case rule out a zero-length chain by
the activation clock. For a positive first pass on a square retain the
neutral second pass at the bottom. Check if the neutral walks that
remain can arise in the presence of the loop obstruction. Losing a
hypothesis in this reduction could leave possible neutral examples,
so state the direction and keep the original event separate from its
necessary subcomputations.
