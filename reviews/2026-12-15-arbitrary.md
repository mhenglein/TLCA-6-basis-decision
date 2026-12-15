# Internal review of the one-repeat reduction

15 December 2026 · [Paper](../output/pdf/one-repeat.pdf) · [LaTeX](../paper/one-repeat.tex) · [Checked proof](https://github.com/mhenglein/TLCA-6-basis-decision/tree/e940030b9412366972104ab448f3c306c49c0cf6/notes/2026-12-15-arbitrary) · [Verification map](../notes/2026-12-15-arbitrary/verification.md)

**Scope.** [Q004](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69), the [one-block family](https://github.com/mhenglein/TLCA-6-basis-decision/issues/89) and the [identity question](https://github.com/mhenglein/TLCA-6-basis-decision/issues/90). The project owner directed the work. The writer records the checks and objections of separate OpenAI Codex readers below. This is internal AI review. No external peer review has taken place.

## First reconstruction of the argument

An independent reader worked from the first manuscript alone, before opening any Lean or earlier reviews. Its SHA-256 was `37971e61eb0522151f767c7623a889da7074890d01ac7271095cfd61607a4d3e`. The reader reconstructed the following chain.

1. In a representative applied to X, follow a single occurrence through three nested expressions. Choose a shortest qualifying walk. All three tests use one instantiation of t.
2. The resulting heads K, U and K imply that the test at the actual rules is β-convertible to K.
3. The record operations implement SK on data. Success gives composition, exchange, then S, supplying the converse.
4. Translate a machine so a move strictly decreases head length whenever the initial observation succeeds.
5. A fixed decoder leaves only the length of one repeated context variable.

The reader withheld acceptance of the first draft. The following changes address the objections.

* **Stored arguments and cost.** Section 2 now gives the pass table, a separate active-path lemma and the set whose minimum is used. Only the walk through the body is counted. Its surrounding contraction and final reduction of the selected term are excluded. Bare U can receive the selected input first. The loop excludes it for the inner and outer tests. The middle test instead excludes K by its two remaining arguments.
* **Freshness.** The reader suggested restricting other arguments and stacks to closed trees. This change would invalidate the minimality argument when a copy of X occurs in a later stack. The minimum ranges over arbitrary inputs and stacks. A selected walk, as opposed to an arbitrary path with the same endpoints, is what protects the argument.
* **Record arithmetic.** The reader queried whether r τ₇ requires a suffix. With r = R(b), the four fields give τ₇ τ₈ Z b τ₃, which reduces to τ₃ already in isolation. The revised proof shows those four arguments, the seven for r r and the remaining suffix for g separately.
* **No η.** A new lemma requires an exposed lambda before abstracting an open equation. The exchange term E_f is distinct from the reader L. The paper gives a direct proof for this shell. Lean instead applies the imported two-witness criterion.
* **Strictness.** The paper now spells out the directed compiler, table and stack rules, instructions and one-step machine simulation. A separate lemma propagates the initial S-step through the opened operation, then through both observation operands and the final suffix. No strictness is postulated inside an unopened record. Confluence and standardization justify the first finite head path.
* **Exact syntax and size.** The revised text gives recursive quotations, binary templates, unary tapes and the diagonal program. The weight recurrence counts the added K, S and I leaves at each abstraction. It gives the same constants as the Lean calculations. The paper now covers the single-target consequence and shows why it fails outside this construction.

## Separate proof reviews

* A first reader of the [two-use sketch](https://github.com/mhenglein/TLCA-6-basis-decision/blob/c53a10f9400ff8456cb0f45ae9da64237ef96e9d/notes/2026-12-15-arbitrary/argument.md) checked the record arithmetic but queried the minimum, suffixes, copying and effective printing. The writer replaced the informal mark argument by [walks](../notes/2026-12-15-arbitrary/SingleArbitrary1215Walk.lean), a [receiver analysis](../notes/2026-12-15-arbitrary/SingleArbitrary1215Heads.lean) and [nested passes](../notes/2026-12-15-arbitrary/SingleArbitrary1215Gate.lean). A [writer](../notes/2026-12-15-arbitrary/SingleArbitrary1215Writer.lean) handles the input syntax.
* A separate reader of [`276582a`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/276582a99669832acc11e1710ec572af03af9232) checked the broad decision theorem and asked about the two versus three names and the scope of binder order. Only the middle case is needed to refute the full decision procedure. [Substitution](../notes/2026-12-15-arbitrary/SingleArbitrary1215Identity.lean) now proves the closed test equivalent to completeness at every ambient size, including zero.
* A formal reader inspected [`6b6d956`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/6b6d956baf2f052f678c1442666e67b3a3b00c2b) and later the delta from [`d9f86e2`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/d9f86e26d55a0d53fcd65f83991ce1b74fd5defc) to [`629277c`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/629277c136d85ec08e98ab87a65c2a2cd8de5fbf). The reader found no gap in the family, source equivalence, context transport or identity reduction. This was a static review. The type of `forcedByReturn` is conversion. The two forward paths start at the instantiated p. They are not a single tagged computation starting at the closed test.
* The formal reader asked for explicit limits. The [counterexample](../notes/2026-12-15-arbitrary/SingleArbitrary1215Identity.lean) has counts (1,2,1) and represents the closed identity despite being incomplete. The size-only questions concern the fixed family. Effectiveness on external encodings and completeness for computably enumerable sets are paper arguments. The binary and unary diagonal contradictions are formal theorems.

The same formal reader compared manuscript SHA-256 `c4e0f903bde59763d431c27cfcc42a27df4cf39f8361f1ed50972f06bc21cc19` directly to the declarations at `629277c`. The reader found no substantive mismatch in quantifier order, literal contexts, program syntax, counts, the closed test, the strict move, input formats or the halting equivalence. Section 8 distinguishes the three paper arguments listed above from their formal counterparts or controls. The reader asked for the S,K criterion to be named in the enumeration argument. The updated text does so and links `criterion` in the formal table.

## Second reading and revisions

The manuscript reader confirmed the corrected exposition of the record erasures, exposed lambda, compiler, strict machine move, decoder arithmetic and outside example. The reader wanted the remaining implicit inductions written out. In the next draft, SHA-256 `a9eb0aaad5b71263b51e4d39a73d545eb0fe6c7257c3b70e1f1d3d6f0c31268c`, we made the following changes.

* Lemmas 4 and 5 state how the input stacks compose, why the minimum deliberately covers more walks than those in the initial computation, and which two heads can remain. Each of the three passes invokes that dichotomy explicitly.
* Example 11 states the invariant for immediate operands and proves preservation through the two rule contractions and subsequent reduction under the variable head.
* Lemma 13 distinguishes opening an application from propagating reductions in the already opened translation. It proves the latter by induction on the source context. Lemma 16 defines the parallel relation and gives the substitution and projection arguments. The imported [head-cost proof](../formal/FrontierResearch/HaltCost.lean) checks the projection and length decrease.
* Lemma 20 gives the compiler for a template with numbered holes. The surrounding bits for the list and K are explicit. The count derivation gives zero weight to variables before abstraction.
* The reader queried whether hardness of the middle case settles the whole promise. We retained the conclusion and added Corollary 2. A decider on the union must be correct on the middle subclass. This implication does not run in reverse, and makes no claim of hardness for each fixed slot. Compare [`middleUndecidable` and `undecidable`](../notes/2026-12-15-arbitrary/SingleArbitrary1215Decision.lean).

On rereading, the reader accepted the scope corollary and found a coherent paper proof. Three remaining details led to edits in the last mathematical draft, SHA-256 `a12478ea494a703f81a88352d057e22af580f756ac950caf15f0c93bee0c900f`.

1. The reader suggested the first tested stack has length one. That would be premature. The stacks initially have the forms `k :: s`, `τ₃ :: d :: s` and `g :: s`, with a possibly different unknown suffix at each pass. A final empty stack does not imply an empty starting suffix. The inner pass uses the head-loop exclusion before concluding K. We stated the prefixes and both length conditions explicitly.
2. Example 11 explicitly carries over the operands inside the first input at a U-step.
3. The proof of Lemma 16 now gives both cases of the head projection with their intermediate terms. The TLCA sheet leaves equality implicit, so the text continues to state the adopted β convention.

On the last targeted reading the paper reader found no remaining mathematical gap in those details. The reader also suggested displaying the optional equation `U w τ₃ d s →* w s`. It follows by appending a stack to the reduction in the second pass. The proof only needs the unsuffixed reduction of v to X, since the general empty-stack argument applies to the subsequent walk.

## Matching the exact receiver lemma

The formal reader checked the same last mathematical draft and confirmed the stack, invariant, projection, template bits and promise arguments. There was one remaining difference in how Lemma 5 was packaged. At [`629277c`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/629277c136d85ec08e98ab87a65c2a2cd8de5fbf), `receiver` identified the two heads and stack lengths. The exclusion of a first suffix operand reaching bare U was used in `oneTest`, with a separate loop proof in `cycle`. The stronger disjunction was not itself the statement of `receiver`.

The writer added [`receiverStrong`](../notes/2026-12-15-arbitrary/SingleArbitrary1215Heads.lean#L67) in [`e940030`](https://github.com/mhenglein/TLCA-6-basis-decision/commit/e940030b9412366972104ab448f3c306c49c0cf6). The second alternative now includes an explicit proof that the next argument has no path to bare U. Both `oneTest` and `twoTest` use this result. The only changes to the manuscript after the last mathematical review are the proof revision and this additional declaration link. The formal reader rechecked the exact delta and confirmed that the strengthened conclusion and its use resolve the objection. Neither reader reported a remaining mathematical blocker for Q004.

## Independent checks and records

The [project integrator](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7747013413) separately reported targeted replays at the two earlier proofs `276582a` and `e5180e3`. They predate the single-use change and the final identity proof.

The writer's [clean extraction and fresh replay](../results/arbitrary-verification.txt) at `e940030b9412366972104ab448f3c306c49c0cf6` covers all 31 scoped modules and 155 imported ones. It matches 242 [exact theorem axiom lists](../results/arbitrary-axioms.txt). The [literal controls](../results/arbitrary-controls.txt) and [independent SK evaluator](../notes/2026-12-15-arbitrary/samples.py) support the arithmetic and encodings. The negative conclusions use proofs, never search limits. Neither the project-wide Lake audit of the new files nor integration into main is implied by this evidence.

The writer then [reconstructed five fixed programs](../notes/2026-12-15-arbitrary/reconstruct.py) from the paper using named variables and explicit bracket abstraction, without reading Lean's printed trees as inputs. All five prefix strings matched the Lean printout byte for byte. The [digest and weights](../results/arbitrary-programs.txt) check this finite calculation. The proof of all counts is separate.

The [typesetting record](../results/arbitrary-paper.txt) identifies the Git source tree, SHA-256 hashes, clean and extracted builds, visual inspection and link checks. The older manuscripts are unchanged historical editions. In particular the ternary companion describes the four-copy frontier at the revision it cites. See the current Q004 record on main for subsequent integrated work.
