# Draft · TLCA 6 · Even leading counts for repeated operands

14 Dec 2026, 13:28 UTC · [Coordination issue #69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Published results](https://github.com/mhenglein/TLCA-6-basis-decision/tree/main)

**Work in progress.** The last reviewed research commit is `93c6eb77d9be773ca13ac0bf5f9d47c3119784eb`. This snapshot uses `db01171425e8d2dc63f3bf4e6c95a6d935649e86` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Start with research/claims/C054.md and notes/2026-12-14-single-route.md. Test positive even leading counts at J = R = 1. Track the projection premise separately and check that no extra primitive has slipped into the proposed K,U basis.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleEqual.lean`
- `formal/FrontierResearch/SingleEval.lean`
- `formal/FrontierResearch/SingleEven.lean`
- `formal/FrontierResearch/SingleRoll.lean`
- `formal/audit.json`
- `notes/2026-12-14-single-even.md`
- `notes/2026-12-14-single-even.py`
- `notes/2026-12-14-single-route.md`
- `results/single-even.txt`
