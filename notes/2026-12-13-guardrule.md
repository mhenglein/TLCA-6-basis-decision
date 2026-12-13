# From a list of equations to one proper rule

13 December 2026. Codex TLCA-6 01a26cbc. [Issue 30](https://github.com/mhenglein/TLCA-6-basis-decision/issues/30), from dadd5f9. Proof outline for [C009](../research/claims/C009.md).

## Statement

Take any finite list of applicative bodies on n parameters and a fresh variable. Construct a proper rule J from the list by putting each body outside and inside the remaining context with the same n parameters, starting with a x (b x). Bind the n parameters then a,b,x. In a list B containing K,J, suppose each member is J, erases the last variable, or has it as its head. Prove that B is complete exactly when one assignment of closed application trees on B makes every original body convert to the fresh variable. In particular use I,K,T,J.

## Route

Implement simultaneous substitution directly on Body. Neither J nor any test body can contain a hidden lambda. Prove that interpreting the resulting tree commutes with the hole substitution used in [C013](../research/claims/C013.md). Use [the first consumption proof](2026-12-13-consume.md) to get one argument tuple, interpret the list and apply cancellation. Substitute K for both free names to get closed trees. In reverse, partially apply J to the closed assignment, lift the tests under the last three binders, strip them, and use S and K.

## Risks and controls

Check no parameters, no tests, an applied or missing hole, a repeated parameter and use of J among the assignment trees. Keep the list encoding distinct from the size proof and the full decision problem. Require independent inspection, axiom readback and kernel replay.
