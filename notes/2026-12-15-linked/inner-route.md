# Test the inner occurrence against the self pass

15 December 2026 · [choice of occurrence](variable.md) · [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69).

In the inner case, x is neutral both on itself and on V. An activated
peak on V follows the second passage. The two zero passes preceding it
imply that x V is unguarded. Try to contradict this by proving that
x V is guarded.

1. Show that if a peak has a guarded target, applying the first
   operand of its list yields a guarded term. At a lift use the
   shift of the guarded target to recover an ordinary peak.
2. For P reducing to U y w with y reducing to K V or U V, consider
   a walk losing one from R(P) into a peak to V followed by another
   peak. Try to guard R(P). For the hard order (neutral, loss)
   the square of P has a source. At the blocked maximum by w use
   the uniform K or last lift test. In the latter case look for
   two consecutive walks into U V P, using the cost of the self
   pass, and use the smaller shield. Check separately the K case
   and the possibility of either terminal.
3. Follow a neutral receiver on a band above V, allowing one
   extra operand after the recorded ones. Transport guards on
   applying that operand. At bare U with two layers, K should
   shorten the band. For U, reduce to the preceding walk test,
   using the unary first slot of V to rule out another inner step.
   Do not assume the extra operand is preserved.
4. On a first slot below x, compare its self-side passage with
   a maximal passage on V. If its action is forced to K or U
   on all inputs, the preceding band argument can start there.
   Test this by induction using the clear self side to exclude U
   at a receiver. Otherwise isolate the failing pair of actions.
   Keep the budget for the x self test separate from that for
   the V calculation. Only the latter pays for the smaller shield.

These are proof targets. The trailing triple remains a separate
question even if this succeeds.
