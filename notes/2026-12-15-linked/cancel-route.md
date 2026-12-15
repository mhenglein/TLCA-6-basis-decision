# Split a maximal composition at the next operand

15 December 2026 · [comparison](comparison.md) · [square test](balance.md).

Suppose a maximal certificate into y starts with z,W and is
followed by another certificate from y. W is blocked. Apply both
z and W to the initial term. Test whether the intermediate output
must still start with W, and whether the initial application folds
into y W. For the binary U case use composition at the first slot,
then recurse once on the receiver certificate and once on the
first slot. A neutral lift before the following certificate would
be a cheaper encounter. Keep both intermediate lists and the cost.

Apply this to the inner case of any maximal pass on v with W
pushed. If there is no wall, try to prove that the operator acts
uniformly as K and is dead, or that a terminal triple is exposed.
A U acting in the second slot can use R(v) on (c v) W. If c acts
as K, the new operand reduces to v. Recurse without changing that
operand under the operator. The recursive operator R(v) must be
live. Test this hypothesis by transporting a neutral walk ending
at the final list back along the chain of folds, or by using the
live operator lemma to obtain a walk on the next input. Do not
treat a preparation as a head path.

For a Switch a uniform K is impossible by the other duty. Look
for two consecutive neutral walks reaching a t after preparation,
with the final activation retained. Try to remove the Switch case
or reduce it to the existence of a precise double zero. Keep the
second computation at the same U node. A zero pair in isolation is
not a counterexample to C085.
