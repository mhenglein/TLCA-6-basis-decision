# The shape of a maximal passage

15 December 2026 · [previous route](guard-route.md) · [C085](../../research/claims/C085.md).

Use the composition argument of SingleTwinJoin, adapting it to a different
rule and an extra case. Keep just the active computation. A certificate of
maximal entry into x can start with a head step, unary K, unary U or a
partial U with a certificate on its first operand. In the last case the
second operand must pass the required application maximally. Also allow
a certificate into R(x) followed by a neutral walk to x. Every certified
operator should be guarded.

Join two successive certificates after pushing one argument. In the
partial U case contract once. First join inside, then certify the
receiver pass and use the result for the outer join. The extra case
can fail when a neutral walk feeds directly into another maximal
certificate. Keep this obstruction with the sum of both costs. Prove
by cost induction that either the requested certificate exists or an
obstruction occurs within the budget. The neutral-walk calculation
above applies because the next certificate implies a guard.

Test the claim on the actual positive pair. The second gain can be
zero, so do not infer that the square is a maximal entry. Separate a
walk on that square followed only by a zero-gain pass. Compare the
result with the old descent and the example where the operator and
operand differ.
