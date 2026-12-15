# Research index

Generated from [registry.json](registry.json). Run `python3 scripts/research.py build`.

Status describes recorded evidence, not an automated judgment of scientific truth.

## Approaches

- [A001: Finite target reduction](../research/approaches/A001.md) (completed)
  - Owner: unassigned
  - Next: C001 supplies the positive certificates used in C027 and C034.

## Claims

- [C001: Two closed β witnesses](../research/claims/C001.md) (established)
  - Owner: unassigned
  - Next: Use C004 for the nonempty negative control.

- [C002: Four open witnesses and a duplicator](../research/claims/C002.md) (established)
  - Owner: unassigned
  - Next: Check the general extraction in Lean.

- [C003: Two open witnesses and three finite checks](../research/claims/C003.md) (established)
  - Owner: unassigned
  - Next: By C025 the two open tests together have no total decision procedure.

- [C004: A selector is necessary and identity alone fails](../research/claims/C004.md) (established)
  - Owner: unassigned
  - Next: Test inputs passing the selector condition against the two open tests.

- [C005: The last argument must be able to leave its final position](../research/claims/C005.md) (established)
  - Owner: unassigned
  - Next: Use the stronger exclusion of repeated blocks in C006.

- [C006: Matching blocks obstruct composition](../research/claims/C006.md) (established)
  - Owner: unassigned
  - Next: Test overlapping factors and side arguments.

- [C007: Two consecutive blocks suffice for composition](../research/claims/C007.md) (established)
  - Owner: unassigned
  - Next: See C008 for an extension to interleaved words.

- [C008: A strictly longest final run gives composition](../research/claims/C008.md) (established)
  - Owner: unassigned
  - Next: C014 handles the tied final run p p q p q.

- [C009: Simultaneous identity equations in one proper rule](../research/claims/C009.md) (established)
  - Owner: unassigned
  - Next: See C022 for formal verification with the helper condition.

- [C010: Head exposure and the exact-one equations](../research/claims/C010.md) (established)
  - Owner: unassigned
  - Next: See C023 for the instantiated encoding and size formula.

- [C011: NP-hardness with I, K, T and one further rule](../research/claims/C011.md) (established)
  - Owner: unassigned
  - Next: See C025 for a fixed number of rules with an undecidable problem.

- [C012: A decision algorithm for finite projection tables](../research/claims/C012.md) (established)
  - Owner: unassigned
  - Next: See C016 for nested fixed-arity calls. Study interactions with partial applications.

- [C013: Matched-context cancellation and list extraction in Lean](../research/claims/C013.md) (established)
  - Owner: unassigned
  - Next: See C021 for the consuming rule and C022 for the whole list.

- [C014: The tied chain p p q p q supplies composition](../research/claims/C014.md) (established)
  - Owner: unassigned
  - Next: Study the residual composition constraints after deleting equal ends.

- [C015: Finite identity tests determine exactly the projections among proper terms](../research/claims/C015.md) (established)
  - Owner: unassigned
  - Next: C025 forces the needed applied behavior over actual input trees.

- [C016: Nested identity tests with one arity per operation are NP-complete](../research/claims/C016.md) (established)
  - Owner: unassigned
  - Next: See C018 for the extension to bare values.

- [C017: Repeated identity tests around the flip can be bypassed](../research/claims/C017.md) (established)
  - Owner: unassigned
  - Next: Handle the initial use of composition on an argument before the checking rule.

- [C018: Bare values and one positive arity per operation are NP-complete](../research/claims/C018.md) (established)
  - Owner: unassigned
  - Next: Handle a partial call that already has its selected operand.

- [C019: Recovering arguments supplied before the selected input](../research/claims/C019.md) (established)
  - Owner: unassigned
  - Next: Combine recovery of early operands with the exact counts in C020.

- [C020: Nested equations with erasers and projection constants](../research/claims/C020.md) (established)
  - Owner: unassigned
  - Next: Allow a binary operation to pass a computed argument when its first operand is already present.

- [C021: The input rule taking the final variable in Lean](../research/claims/C021.md) (established)
  - Owner: unassigned
  - Next: C025 rules out a decision procedure for the unrestricted basis problem.

- [C022: The proper rule for simultaneous identity equations in Lean](../research/claims/C022.md) (established)
  - Owner: unassigned
  - Next: C025 uses a shortest generic path to force one operation.

- [C023: The four-rule exact-one reduction and exact size in Lean](../research/claims/C023.md) (established)
  - Owner: unassigned
  - Next: The unbounded problem is settled separately in C025.

- [C024: A simultaneous restriction on solutions over the checking input](../research/claims/C024.md) (established)
  - Owner: unassigned
  - Next: C025 excludes a use of the checking rule by bounding its suffix counts.

- [C025: Undecidability for thirteen proper combinators](../research/claims/C025.md) (established)
  - Owner: unassigned
  - Next: Use C026 for the full Turing proof and C027 for the many-one corollary.

- [C026: Direct Turing undecidability on binary proper inputs](../research/claims/C026.md) (established)
  - Owner: unassigned
  - Next: C033 sharpens the direct Turing result in both size and arity.

- [C027: Many-one completeness for the computably enumerable sets](../research/claims/C027.md) (established)
  - Owner: unassigned
  - Next: See C034 for a different, formal halting equivalence at the sharp bounds.

- [C028: Undecidability with three rules of arity at most five](../research/claims/C028.md) (established)
  - Owner: unassigned
  - Next: C031 achieves arity three with two fixed rules.

- [C029: Undecidability for K and one six-argument proper rule](../research/claims/C029.md) (established)
  - Owner: unassigned
  - Next: C033 reduces arity to three at this size.

- [C030: A proper basis contains two distinct rules](../research/claims/C030.md) (established)
  - Owner: unassigned
  - Next: Together with C032 this is the lower bound attained in C033.

- [C031: Undecidability for three distinct rules of arity at most three](../research/claims/C031.md) (established)
  - Owner: unassigned
  - Next: The two-rule version is C033.

- [C032: Every proper basis needs a rule of arity at least three](../research/claims/C032.md) (established)
  - Owner: unassigned
  - Next: C033 attains the lower bound with just two rules.

- [C033: Undecidability for K and one ternary proper combinator](../research/claims/C033.md) (established)
  - Owner: unassigned
  - Next: C034 supplies the direct halting equivalence for this family.

- [C034: Halting reduces to completeness with K and a single ternary rule](../research/claims/C034.md) (established)
  - Owner: unassigned
  - Next: Keep the machine equivalence separate from the ordinary proof enumeration.

- [C035: Only one parameter needs unbounded multiplicity](../research/claims/C035.md) (established)
  - Owner: unassigned
  - Next: Reduce each of the two fixed counts to one, or decide that class.

- [C036: Exact criterion for a shared last-argument tree](../research/claims/C036.md) (established)
  - Owner: unassigned
  - Next: Check nonuniform copies separately.

- [C037: A necessary nested occurrence when only the last argument repeats](../research/claims/C037.md) (established)
  - Owner: unassigned
  - Next: Use C041 for the stronger final inner position.

- [C038: Necessary shapes for simply typable single-repeat candidates](../research/claims/C038.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C039: The sharp arity bound survives βη but the class of bases changes](../research/claims/C039.md) (established)
  - Owner: unassigned
  - Next: Test the converse of the machine reduction with latent binders.

- [C040: Exact classification without self-application of the repeated last parameter](../research/claims/C040.md) (established)
  - Owner: unassigned
  - Next: Decide the remaining four-copy traces, starting with b (t x) ((x x) x).

- [C041: The inner list ends at a leaf, with an exact test when the child is last](../research/claims/C041.md) (established)
  - Owner: unassigned
  - Next: Decide the remaining four-copy traces, starting with b (t x) ((x x) x).

- [C042: Free-head exclusions for prefixes and unary iterates](../research/claims/C042.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C043: Bases with a repeated first argument and one trailing copy](../research/claims/C043.md) (established)
  - Owner: unassigned
  - Next: C044 treats every number of trailing copies.

- [C044: One closed projection tests all repeated-first powers](../research/claims/C044.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C045: Exact projection traces for the remaining last-repeat shapes](../research/claims/C045.md) (established)
  - Owner: unassigned
  - Next: C101 settles the unrestricted gain test. The height-three instance remains open.

- [C046: Iterated diagonals and the four-leaf reduction](../research/claims/C046.md) (established)
  - Owner: unassigned
  - Next: Discharge the positive powers premise and test the boundary when the repeated head takes itself as a later argument.

- [C047: One linear target tests every ternary rule with K](../research/claims/C047.md) (established)
  - Owner: unassigned
  - Next: Bound open witnesses or prove a terminating exclusion test on the single-repeat promise.

- [C048: Exactly three bases among the 180 four-leaf bodies using all binders](../research/claims/C048.md) (established)
  - Owner: unassigned
  - Next: Which U t b x = b (t x) {b}^r admit a depth-two projection?

- [C049: A stack bound and the six bases with three copies of the last argument](../research/claims/C049.md) (established)
  - Owner: unassigned
  - Next: Extend selected-occurrence bounds to iterated squares.

- [C050: Odd leading counts give bases at J = R = 1](../research/claims/C050.md) (established)
  - Owner: unassigned
  - Next: Verify the two uniform constructions in Lean and test the syntactic boundary beyond simple types.

- [C051: Two unbounded positive families with a trailing argument](../research/claims/C051.md) (established)
  - Owner: unassigned
  - Next: Use C077 for inner chains and test unrestricted inner blocks.

- [C052: A conditional leaf test for one trailing tree](../research/claims/C052.md) (established)
  - Owner: unassigned
  - Next: C101 settles the unrestricted gain test. The height-three instance remains open.

- [C053: Chains of factors with equal weight give bases](../research/claims/C053.md) (established)
  - Owner: unassigned
  - Next: Extend C076 to factors with unequal weights.

- [C054: Net gain above a threshold gives unbounded projections](../research/claims/C054.md) (established)
  - Owner: unassigned
  - Next: C101 settles the unrestricted gain test. The height-three instance remains open.

- [C055: All leading counts at J = R = 1](../research/claims/C055.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C056: Net arity criterion for all last-repeat forms](../research/claims/C056.md) (established)
  - Owner: unassigned
  - Next: C101 settles the unrestricted gain test. The height-three instance remains open.

- [C057: Exact decision for all repeated-first powers](../research/claims/C057.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C058: Decision without a direct self argument](../research/claims/C058.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C059: Closed gain with no leading copies](../research/claims/C059.md) (established)
  - Owner: unassigned
  - Next: Determine which exclusions survive when an earlier repeated head takes itself as a later operand.

- [C060: Verified decision under the two occurrence and syntax restrictions](../research/claims/C060.md) (established)
  - Owner: unassigned
  - Next: Use the decision as a baseline for the word conditions of C061.

- [C061: Prefix and total weight exclusions for repeated-first words](../research/claims/C061.md) (established)
  - Owner: unassigned
  - Next: Continue from C062 at LLD with zero or one leading copy.

- [C062: Closed exchange obstruction for repeated-first sections](../research/claims/C062.md) (established)
  - Owner: unassigned
  - Next: Characterize changes of head at an ending L and at zero or one leading copy.

- [C063: Every projection and open exchange without open composition](../research/claims/C063.md) (established)
  - Owner: unassigned
  - Next: Find a change of head that suffices for composition when projections are available.

- [C064: A single final D before L blocks closed exchange and open composition](../research/claims/C064.md) (established)
  - Owner: unassigned
  - Next: Test what the invariant permits with zero or one leading slot.

- [C065: Multiple final D letters before L reduce completeness to one gain test](../research/claims/C065.md) (established)
  - Owner: unassigned
  - Next: Use the uniform action of C066 and investigate the gain condition for shorter leading lists.

- [C066: A Boolean test decides all bare words with at least two leading copies](../research/claims/C066.md) (established)
  - Owner: unassigned
  - Next: Determine the exact test at zero or one leading copy, especially when one copy trails.

- [C067: A suffix starting LD obstructs exchange at zero or one leading copy](../research/claims/C067.md) (established)
  - Owner: unassigned
  - Next: Check sufficiency of projection depth at zero leading copies, first for LLDL and r=2.

- [C068: One leading copy reduces every bare word to a closed projection after syntax checks](../research/claims/C068.md) (established)
  - Owner: unassigned
  - Next: Settle whether every surviving word with one leading copy admits the projection when 1 ≤ d ≤ r.

- [C069: Every one-leading word ending L is decided with at least two trailing copies](../research/claims/C069.md) (established)
  - Owner: unassigned
  - Next: Check the single trailing copy when the total is one.

- [C070: A Boolean decision for every one-leading word with at least two trailing copies](../research/claims/C070.md) (established)
  - Owner: unassigned
  - Next: Can one control at a time suffice at r=d=1?

- [C071: The three word checks decide every one-leading rule with positive trailing count](../research/claims/C071.md) (established)
  - Owner: unassigned
  - Next: Decide literal words without a leading copy, including the extra obstruction when one copy trails.

- [C072: With two trailing copies and none leading, words starting LLD and ending L without DD obstruct exchange](../research/claims/C072.md) (established)
  - Owner: unassigned
  - Next: Test whether this extra rejection and the three word checks suffice at zero leading and two or more trailing copies.

- [C073: With no leading and at least two trailing copies, four checks and one projection suffice and are necessary](../research/claims/C073.md) (established)
  - Owner: unassigned
  - Next: Supply the strict gain from the first three tests, including the LLD exclusions.

- [C074: Four word checks decide every zero-leading rule with at least two trailing copies](../research/claims/C074.md) (established)
  - Owner: unassigned
  - Next: Use C075 for one trailing copy and investigate nonleaf substitutions.

- [C075: A Boolean test decides every literal word with at least one trailing copy](../research/claims/C075.md) (established)
  - Owner: unassigned
  - Next: Find exact tests for nonleaf substitutions in the word or the external lists.

- [C076: All nonempty equal-weight chains work, including every nonleaf factor with a final leaf](../research/claims/C076.md) (established)
  - Owner: unassigned
  - Next: See C095 for the right triple. C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C077: An exact inner-list threshold for square chains and right combs](../research/claims/C077.md) (established)
  - Owner: unassigned
  - Next: Use the strict counterexample in C078 to separate path necessity from sufficiency.

- [C078: An exclusion test for ternary bodies and a decision for perfect-factor lists](../research/claims/C078.md) (established)
  - Owner: unassigned
  - Next: Test a strict activation-time comparison at self-application, especially for nonleaf final blocks.

- [C079: Activation time excludes self-application paths and simultaneous perfect lists](../research/claims/C079.md) (established)
  - Owner: unassigned
  - Next: Determine what can replace the delay hypothesis with a single trailing block.

- [C080: Four copies of the last slot reduce to the right triple](../research/claims/C080.md) (established)
  - Owner: unassigned
  - Next: See C095 for the right triple. C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C081: A single perfect tree after b (a z) always fails](../research/claims/C081.md) (established)
  - Owner: unassigned
  - Next: See C095 for the right triple. C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C082: Two return equations give three families of bases with arbitrary terminal trees](../research/claims/C082.md) (established)
  - Owner: unassigned
  - Next: What happens at height two with one leading slot?

- [C083: A clock exclusion for repeated terminal right triples](../research/claims/C083.md) (established)
  - Owner: unassigned
  - Next: See C095 for the right triple. C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C084: Exclude a nonleaf first block under the perfect-tree cost bound](../research/claims/C084.md) (established)
  - Owner: unassigned
  - Next: Determine how a first leaf changes the classification.

- [C085: A basis with one trailing right triple forces two linked passes](../research/claims/C085.md) (established)
  - Owner: unassigned
  - Next: See C095 for the right triple. C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C086: A leading leaf and a tall perfect or irregular block give a basis](../research/claims/C086.md) (established)
  - Owner: unassigned
  - Next: Extend the dispatch construction beyond the square recurrence.

- [C087: Existence of an accepting seven-command table is decidable](../research/claims/C087.md) (established)
  - Owner: unassigned
  - Next: Can a different family of tables capture all successful programs?

- [C088: Two perfect leading blocks reduce to four exceptional pairs in Lean](../research/claims/C088.md) (established)
  - Owner: unassigned
  - Next: Close or exclude the remaining heights without assuming that a failed table is decisive.

- [C089: Double descent supplies closed probes at heights five and six](../research/claims/C089.md) (established)
  - Owner: unassigned
  - Next: Try the change of state list in C090 at height three.

- [C090: Two state lists give a closed basis at perfect height four](../research/claims/C090.md) (established)
  - Owner: unassigned
  - Next: At height three, can one pass from a two-transition list to another while keeping an extra erasure?

- [C091: A finite return table decides inner chains with independently chosen factors](../research/claims/C091.md) (established)
  - Owner: unassigned
  - Next: Can unequal perfect factors ending in a leaf be decided when that last pair also occurs in an earlier factor?

- [C092: Changing the returned term gives bases beyond the fixed table](../research/claims/C092.md) (established)
  - Owner: unassigned
  - Next: For Q=z ((z z) (z z)), can a closed program both change the term and gain a layer at the second square?

- [C093: A second leading block with an arbitrary subtree at every multiplicity from 28](../research/claims/C093.md) (established)
  - Owner: unassigned
  - Next: Can a different transfer cross the two divergent controls at perfect height three?

- [C094: An active open pass gains two but its next return loses a layer](../research/claims/C094.md) (established)
  - Owner: unassigned
  - Next: Can a pure program realize the gain on a fresh variable with only inert extra operands?

- [C095: One right triple has exact net gain one and completes the four-copy classification](../research/claims/C095.md) (established)
  - Owner: unassigned
  - Next: C099–C101 settle the remaining positions and general gain test. The height-three instance remains open.

- [C096: Repeating only the middle argument makes basis testing undecidable](../research/claims/C096.md) (established)
  - Owner: unassigned
  - Next: All three positions are settled for unbounded counts. The height-three instance remains open.

- [C097: One fixed iterated block suffices for the halting reduction](../research/claims/C097.md) (established)
  - Owner: unassigned
  - Next: All three positions are settled for unbounded counts. The height-three instance remains open.

- [C098: Representing the identity alone is undecidable with one repeated argument](../research/claims/C098.md) (established)
  - Owner: unassigned
  - Next: All three positions are settled for unbounded counts. The height-three instance remains open.

- [C099: Basis testing and the identity are undecidable with just the first argument repeated](../research/claims/C099.md) (established)
  - Owner: unassigned
  - Next: All three positions are settled for unbounded counts. The height-three instance remains open.

- [C100: Basis testing and the first of three are undecidable when only the last argument repeats](../research/claims/C100.md) (established)
  - Owner: unassigned
  - Next: Can one fixed block at a single site suffice for the last position?

- [C101: The closed gain search is undecidable even with two trailing blocks](../research/claims/C101.md) (established)
  - Owner: unassigned
  - Next: Which smaller families admit a decision procedure for the gain test?

## Experiments

- [E001: Two repeated blocks and a missing flip](../experiments/records/E001.md) (completed)
  - Owner: unassigned
  - Next: Compare any extension to the same five controls.

- [E002: Replay the longest-run identities](../experiments/records/E002.md) (completed)
  - Owner: unassigned
  - Next: Check tied runs under any new construction.

- [E003: Replay finite projection tables](../experiments/records/E003.md) (completed)
  - Owner: unassigned
  - Next: Test any extension with non-projection entries.

- [E004: Contract the tied-chain witness](../experiments/records/E004.md) (completed)
  - Owner: unassigned
  - Next: Test new chain constructions by direct contraction.

- [E005: Check closed assignments for nested calls with fixed arities](../experiments/records/E005.md) (completed)
  - Owner: unassigned
  - Next: See E006 for the added unary alternatives on this control.

- [E006: Bare functions, retained data and the marker alternatives](../experiments/records/E006.md) (completed)
  - Owner: unassigned
  - Next: See E007 for a test of multiple positive arities.

- [E007: Read arguments stored in shorter calls](../experiments/records/E007.md) (completed)
  - Owner: unassigned
  - Next: See E008 for the separate case of nested erasers.

- [E008: Count erasers and check the actual messages](../experiments/records/E008.md) (completed)
  - Owner: unassigned
  - Next: Test payloads at two positive arities of one operation.

## Questions

- [Q001: Can simultaneous abstraction be decided?](../research/questions/Q001.md) (resolved)
  - Owner: unassigned
  - Next: See C003 and C025. Separate component tests may have different behavior.

- [Q002: Can a halting test be enforced by proper combinators?](../research/questions/Q002.md) (resolved)
  - Owner: unassigned
  - Next: C027 uses certificate search. C034 checks halting directly at the sharp bounds.

- [Q003: Can one abstract only the last variable?](../research/questions/Q003.md) (resolved)
  - Owner: unassigned
  - Next: See C025 for the general decision question.

- [Q004: Is completeness decidable when only one parameter repeats?](../research/questions/Q004.md) (resolved)
  - Owner: unassigned
  - Next: All three positions are settled for unbounded counts. The height-three instance remains open.

- [Q005: Does individual simple typing of the primitives change decidability?](../research/questions/Q005.md) (open)
  - Owner: unassigned
  - Next: Test the individually simply typable case with two repeated binders.

- [Q006: Is the closed βη basis problem decidable?](../research/questions/Q006.md) (open)
  - Owner: unassigned
  - Next: Try to replace exact head counts with a measure stable under η.
