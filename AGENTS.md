# Research operating rules

The repository is the shared memory of the project. A chat, notebook, local
branch, or issue comment may contain useful context, but an important result is
not part of the project until it is recorded here.

## Before starting

Read these files in order:

1. `research/problem.md` for the exact question and notation.
2. `STATE.md` for the current frontier and active ownership.
3. `research/INDEX.md` and `research/registry.json` for existing records.
4. The relevant approach, claim, experiment, or conjecture record.

Search open issues and recent pull requests before repeating an approach. Use a
scoped issue claim for non-trivial research, review, formalization, tooling, or
documentation work. An unassigned record or a quiet branch is not free work.

## Established problem statement

Once the user approves the problem statement, `research/problem.md` is read-only
for agents unless the user explicitly authorizes a change. Record ambiguities
and proposed corrections in a GitHub Issue. Explore variants in separate
research records, clearly distinguishing them from the approved problem.

Update `STATE.md` and research records within your assigned scope as knowledge
changes. New findings do not authorize changes to the approved research target.

## Scientific method

- Take one precise question at a time. State the target, assumptions, and acceptable outcomes.
- Write an end-to-end route before substantial implementation or formalization.
- Define every object, constructor, transition, quantifier, and boundary case.
- Test the weakest statement that would answer the question. Do not replace a missing global argument with a growing list of local lemmas.
- Try targeted falsification early. Keep a direct independent predicate or checker for important witnesses and counterexamples.
- Separate conjectures, proof sketches, ordinary proofs, formal proofs, and bounded computation.
- A bounded or interrupted search is `UNKNOWN`, not `NO`.
- Record failed, repaired, and inconclusive attempts. Preserve the old argument and link the repair.
- Finish each investigation with result, evidence, confidence or status, limitations, implications, and one next question.
- If a claim changes, inspect its dependents and record which uses were rechecked. Do not silently leave an old claim at a known entry point.

## Canonical records

`research/registry.json` is the source for record metadata. `research/INDEX.md`
is generated. Stable IDs are never reused:

- `Axxx`: approach or workstream.
- `Cxxx`: exact mathematical claim.
- `Exxx`: reproducible experiment.
- `Qxxx`: open conjecture or structural hypothesis.

Each record has `id`, `title`, `status`, `path`, `owner`, `next_step`,
`depends_on`, `evidence`, and `reviews`. Evidence and review paths are
repository-relative. The checker enforces the record shape and status rules; it
does not prove mathematics. A `C` record marked `established` or `refuted` must
name both evidence and review paths.

Keep source papers in `sources/` with provenance and checksums. Keep dated
working notes in `notes/`. Keep compact, reproducible outputs in `results/`.
Never commit credentials, scratch exports, or extracted private data.

## Collaboration and integration

Exploration may be parallel. Integration is serialized and reviewed.

- Use a named branch and separate worktree for each implementation or proof attempt, branched from current `origin/main` rather than from another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, and if a speculative multi-step route is not yet ready for `main`, keep pushing to the same branch instead of stacking new branch names. If a repo already has more than 5 unmerged worker branches, integrate and retire ready branches before opening new ones.
- Give each worker a base commit, exact question, allowed paths, dependencies, limits, and required evidence.
- Use one writer per path. Shared ledgers, generated indexes, import aggregators, and workflows need an explicit integrator.
- Research workers do not publish directly to `main`. An owner-authorized integrator reviews and validates the combined tree.
- Record a visible issue claim with session, base SHA, branch, write paths, excluded paths, validation plan, and local-only work.
- Release file ownership explicitly when stopping, completing, or handing off. A timestamp, missing assignee, or queued task does not release a path.
- Preserve disagreements and competing results until evidence resolves them. Do not overwrite a worker's branch or use force updates.

Before integration, re-read the current `main`, issue comments, and branch
heads. Check the actual patch and declarations, then run the relevant checks on
the combined tree. Record exact revisions and distinguish `PASS`, `FAIL`,
`PENDING`, `SKIPPED`, and `NOT RUN`. A skipped check is not a pass.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.

## Formalization and review

Use formalization when it resolves a named semantic risk, disputed implication,
or stable critical dependency. Keep existing proof interfaces stable while an
argument is still being explored. A compiled theorem is not a complete result
until its ordinary meaning, hypotheses, imported definitions, and dependency
scope have been read back.

Independent review should check definitions, quantifiers, both directions of a
reduction, imported theorem hypotheses, and coverage or termination. A second
implementation that repeats the same optimization is not independent evidence.

## Publication standard

Apply these rules to every paper, companion, appendix and later revision.

- Keep each editable `.tex` in `paper/` authoritative. Use a single-column 11 pt A4 `article` with about 30 mm margins, Latin Modern or Computer Modern text and matching mathematics. Use black text, justified paragraphs, normal indentation, a conventional title, existing byline, date, abstract, numbered sections, simple page numbers and discreet clickable links.
- Use semantic theorem and proof environments, proper math mode, aligned displays, automatic numbering, labels, cross-references and citations. Use the AMS packages, mathtools, microtype, booktabs, hyperref and cleveref as appropriate. Use BibTeX or an equivalent structured bibliography. Include every required figure, style file and bibliography in the distribution. Allow natural pagination. Avoid decorative headers, manual page breaks, custom heading styles and repeated disclosures.
- State the question, convention, central idea and main result early. Include examples, full arguments, historical credit, limitations and open questions where relevant. Keep the paper independently readable. Put extensive technical material in appendices or a companion. Separate mathematical proofs, formal theorems, experiments and conjectures. Keep formal links and reproduction instructions together in a verification section.
- Check against the previous edition and the actual formal statements. Preserve hypotheses, quantifiers, negative results, dependencies, citations, authorship and AI disclosures. Do not add unsupported priority claims. Have an independent reader review the changes for readability and mathematical fidelity. Resolve substantive objections and record remaining limits.
- Run `python3.12 paper/build.py` with Tectonic 0.17.0. Update that builder if local dependencies change. Keep each matching PDF at its established `output/pdf/` path, including `output/pdf/undecidability.pdf`. Publish the standalone `output/TLCA-6-LaTeX.zip`. Link the primary PDF, source, archive, proof and commands in the README.
- Rebuild from clean sources and the extracted archive with bounded resources. Check the PDFs against the rebuild, inspect every rendered page, check references and formal destinations, and resolve clipping, missing glyphs, unresolved citations and significant warnings. Update affected links and distinguish earlier verification receipts by revision. Run the repository checks, publish to the public default branch through the integration workflow and verify the public files by readback.
- Publishing the repository is separate from submitting a manuscript, posting a preprint, contacting researchers or changing authorship. Obtain separate authorization for those actions.

## Reproducibility

Record commands, inputs, seeds, limits, tool versions, source hashes, and the
commit used. Run the repository checks after organizational changes and the
experiment commands relevant to changed files. Run `scripts/reproduce.py` from
a clean committed checkout before calling a result reproducible.
