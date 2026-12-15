# Examine the forced double zero

15 December 2026 · [final first slot](end-route.md).

At x = U d t in the guarded case, d is live. In the two zeros,
the self pass must use the inner route and the live d cannot gain
one by the activation comparison. Thus t passes d x maximally.
Apply the two-operand cancellation repeatedly along the guarded
first slots of t. A terminal must occur. Try to retain the fold
down to R(d x), the neutral walk to d x and the strict activation
comparison. Test the same argument for x = R(U t) in the other
case. A guard by a strictly losing second slot can occur there.
Keep the earlier cost bound. Combine the resulting tests into an
explicit conditional implication for the original closed problem.
