# Research index

Generated from [registry.json](registry.json). Run `python3 scripts/research.py build`.

Status describes recorded evidence, not an automated judgment of scientific truth.

## Approaches

- [A001: Finite target reduction](../research/approaches/A001.md) (completed)
  - Owner: unassigned
  - Next: C001 supplies the positive certificate used in C027.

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
  - Next: No decision gap remains. The proof does not establish a minimum number of rules.

- [C027: Many-one completeness for the computably enumerable sets](../research/claims/C027.md) (established)
  - Owner: unassigned
  - Next: Ordinary corollary. A formal many-one classification is separate from C026.

- [C028: Undecidability with three rules of arity at most five](../research/claims/C028.md) (supported)
  - Owner: TLCA 6 bounds, issue 52
  - Next: Review and replay jointly with the two-rule proof.

- [C029: Undecidability for K and one six-argument proper rule](../research/claims/C029.md) (supported)
  - Owner: Bounds integrator, issue 55
  - Next: Check both independent reviews and clean replay.

- [C030: A proper basis contains two distinct rules](../research/claims/C030.md) (supported)
  - Owner: Bounds integrator, issue 57
  - Next: Check review and replay under the closed beta convention.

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
  - Next: See C027 for a direct reduction from halting.

- [Q003: Can one abstract only the last variable?](../research/questions/Q003.md) (resolved)
  - Owner: unassigned
  - Next: See C025 for the general decision question.
