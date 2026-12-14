# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/28fcd42398d195bdfac46d70eb115cd2784cbd99) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/d39eca1034c91d8c2cae5817de5e8abe25fa7382)

Main includes the verified work through `df8fc0fe1588f43125fd329c11e439e23b7730c8` and supersedes the earlier draft for those results. This snapshot uses research revision `c5947610f8225ada2dde677635b3cf7170cc97e5` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C058 uses the ordinary positive proof C057. Check the new no-leading-copy construction for all J ≥ 1 and R ≥ 2 by independent replay, then check separately what remains at positive leading counts.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleDeck.lean`
- `formal/FrontierResearch/SingleExit.lean`
- `formal/FrontierResearch/SingleGrid.lean`
- `formal/FrontierResearch/SingleLift.lean`
- `formal/FrontierResearch/SingleLine.lean`
- `formal/FrontierResearch/SingleList.lean`
- `formal/FrontierResearch/SingleNoLead.lean`
- `formal/FrontierResearch/SingleRamp.lean`
- `formal/FrontierResearch/SingleSchedule.lean`
- `formal/FrontierResearch/SingleStrip.lean`
- `formal/audit.json`
- `notes/2026-12-14-single-nolead.py`
- `notes/2026-12-14-single-powers.py`
- `results/single-nolead.txt`
