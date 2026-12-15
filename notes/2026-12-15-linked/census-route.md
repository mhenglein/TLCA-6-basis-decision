# Checking the consequences of the linked bound

15 December 2026 · [answer](answer.md) · [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69).

The target is the final four-copy consequence for fixed K, with
a and b occurring once and the last binder z four times. No other
multiplicity or choice of binder is in scope.

1. Combine the existing seed's neutral passes with its activation
   to check sharpness. Use the old K counterexample for loss of
   origin. Check the statement for literal β-conversion to F and
   the closed projection λf x y.f using the grouping lemma and K
   reductions under the binder.
2. Turn the exact equivalence into an executable test. List the
   nine retracts in each order and four exceptional bodies. Prove
   coverage by the partitions of three z leaves over the block
   lists. Reject duplicate bodies and check all 22 positives.
3. Check the total count by the number of shapes and placements,
   independently of the original enumeration. If feasible, also
   prove the cardinalities in Lean by disjoint decompositions, with
   a small explicit checker and no native evaluation axiom.
4. Compare the results to the earlier four-copy count including
   the unique unresolved case. Check the left versus right triple
   and guard the input restrictions. Use a clean, single-thread
   replay for the final combined claims and preserve the earlier
   evidence.

This is a finite consequence of the classification. Enumeration
alone cannot reject even one basis on the evidence of a finite
program search.
