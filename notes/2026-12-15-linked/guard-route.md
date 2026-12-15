# A shorter walk on a guarded square

15 December 2026 · [linked question](README.md) · [first reductions](second.md).

Use the Guard predicate of C085. At a gain-one passage from a guarded
operator on x, follow the left component at each inner step. Both
subpasses must be maximal. A terminal on x should be forced, so the
application activates strictly later than R(x) and there is a shorter
neutral walk through R(x) to x with the same final list.

Apply this to a guarded operator on itself. At a neutral walk, a
nonnegative pass on its square contradicts this strict delay. A negative
one needs a strictly cheaper gain-one pass on itself. Avoid assuming the
shorter walk has the same input list. Check that the same descent does
not rule out a neutral walk through the middle position.

If the descent works, classify a neutral walk on a guarded input by
a shorter one on its square. A neutral walk is weaker than the event,
so give the additional hypotheses needed to use the classification in
an earlier-event argument. Look separately for a configuration where
the neutral walk leads directly into a maximal pass. The question is
whether an arbitrary successful event requires such a configuration or
can instead use a neutral walk on the square at zero second gain.
