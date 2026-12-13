# From a list of equations to one proper rule

13 December 2026. Codex TLCA-6 01a26cbc. [Issue 30](https://github.com/mhenglein/TLCA-6-basis-decision/issues/30), from dadd5f9. Proof for [C009](../research/claims/C009.md).

## Statement

Take any finite list of applicative bodies on n parameters and a fresh variable. Construct a proper rule J from the list by putting each body outside and inside the remaining context with the same n parameters, starting with a x (b x). Bind the n parameters then a,b,x. In a list B containing K,J, suppose each member is J, erases the last variable, or has it as its head. Prove that B is complete exactly when one assignment of closed application trees on B makes every original body convert to the fresh variable. In particular use I,K,T,J.

## Route

Implement simultaneous substitution directly on Body. Neither J nor any test body can contain a hidden lambda. Prove that interpreting the resulting tree commutes with the hole substitution used in [C013](../research/claims/C013.md). Use [the first consumption proof](2026-12-13-consume.md) to get one argument tuple, interpret the list and apply cancellation. Substitute K for both free names to get closed trees. In reverse, partially apply J to the closed assignment, lift the tests under the last three binders, strip them, and use S and K.

## Risks and controls

Check no parameters, no tests, an applied or missing hole, a repeated parameter and use of J among the assignment trees. Keep the list encoding distinct from the size proof and the full decision problem. Require independent inspection, axiom readback and kernel replay.

## Checked implications

[Guard.lean](../formal/FrontierResearch/Guard.lean) uses the newest name as hole. The function `old` skips the two names a,b inserted before it. The nested tree built by `layer` is a Body. In particular arbitrary tests do not introduce any new constants. The theorems `put_run` and `layer_run` identify each substitution and the resulting tree with the corresponding operation on contexts. The order in the list is the order from outside to inside.

For necessity, `read` uses the distinguished rule and the same older argument tuple at every occurrence. Applying `extract` to the interpreted wrapping forces each row on that tuple. The closing substitution replaces both f and g by K. Its effect on any older tree is a literal closed expression over B. Its effect on the hole is the single free variable in a one-variable context. For sufficiency, `open_test` lifts that equation back to three names. `reveal` then strips the wrappers under a,b,x, yielding S. Supplying the witnesses and using the K member proves completeness.

[The general theorem](../formal/FrontierResearch/Guard.lean#L165) assumes B contains K,J and every other rule either erases its last parameter or has it at the head. [The four-rule theorem](../formal/FrontierResearch/Guard.lean#L173) discharges this condition for I,K,T and the constructed rule. The controls cover an empty list, a test with x x, a test omitting x, and a repeated parameter instantiated by K I J. Thus the positive examples include a literal use of the checking rule in the witness. This does not imply that a solution by arbitrary closed terms can be used.
