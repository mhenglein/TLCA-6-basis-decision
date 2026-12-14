# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/14be514156d1d47b8564decbad0584ae5a33f6bf) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/440d1e4aad8ace30336e16198af21e998d344578)

Main includes the verified work through `7c11af4c59bad7fa3da0cece82b52fb1fce95865` and supersedes the earlier draft for those results. This snapshot uses research revision `0076fce8bcd352397f6c2f311ad8493bc6dae040`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check the gain construction for a final L and the proposed decision for one leading and at least two trailing copies. Rerun the literal word controls and both audits. Separate the case with just one trailing copy.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleFinalDecision.lean`
- `formal/FrontierResearch/SingleFinalExit.lean`
- `formal/FrontierResearch/SingleFinalFlow.lean`
- `formal/FrontierResearch/SingleFinalLayout.lean`
- `formal/FrontierResearch/SingleFinalPad.lean`
- `formal/FrontierResearch/SingleFinalPair.lean`
- `formal/FrontierResearch/SingleFinalPeel.lean`
- `formal/FrontierResearch/SingleFinalPieces.lean`
- `formal/FrontierResearch/SingleFinalReset.lean`
- `formal/FrontierResearch/SingleFinalValue.lean`
- `formal/FrontierResearch/SingleFinalWidth.lean`
- `formal/FrontierResearch/SingleRackConfig.lean`
- `formal/FrontierResearch/SingleRackCut.lean`
- `formal/FrontierResearch/SingleRackExit.lean`
- `formal/FrontierResearch/SingleRackLayer.lean`
- `formal/FrontierResearch/SingleRackLayout.lean`
- `formal/FrontierResearch/SingleRackPrescribe.lean`
- `formal/FrontierResearch/SingleRackProgram.lean`
- `formal/FrontierResearch/SingleRackReturn.lean`
- `formal/FrontierResearch/SingleRackSelect.lean`
- `formal/FrontierResearch/SingleRackStart.lean`
- `formal/FrontierResearch/SingleRackTuning.lean`
- `formal/FrontierResearch/SingleRackValue.lean`
- `formal/audit.json`
- `notes/2026-12-14-single-ld.md`
- `notes/2026-12-14-single-ld.py`
- `notes/2026-12-14-single-rack.md`
- `notes/2026-12-14-single-rack.py`
- `notes/2026-12-14-single-route.md`
- `results/single-ld.txt`
- `results/single-rack.txt`
