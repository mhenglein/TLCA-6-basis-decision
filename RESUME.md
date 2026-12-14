# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/f46140e448505d87cdc5ffc8a125cd43a5b0c829) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/9c87cf2c34eb0e82960e0d7162582d3959adc2d8)

Main includes the verified work through `4d96d3b3c73a8db2b1341dc0c883c010244d1e35` and supersedes the earlier draft for those results. This snapshot uses research revision `1cbde2eeb6582aff1f08fa24b4ad460a6f8fc965`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C071 settles one leading copy. Recheck the four tests and remaining projection at zero leading and at least two trailing copies. Run the complete proof audit and compare the fresh receipt to SingleBlankCriterion before integration.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleBlankBase.lean`
- `formal/FrontierResearch/SingleBlankChoice.lean`
- `formal/FrontierResearch/SingleBlankCompose.lean`
- `formal/FrontierResearch/SingleBlankCriterion.lean`
- `formal/FrontierResearch/SingleBlankDelay.lean`
- `formal/FrontierResearch/SingleBlankDepth.lean`
- `formal/FrontierResearch/SingleBlankLayer.lean`
- `formal/FrontierResearch/SingleBlankMark.lean`
- `formal/FrontierResearch/SingleBlankPass.lean`
- `formal/FrontierResearch/SingleBlankPeel.lean`
- `formal/FrontierResearch/SingleBlankReach.lean`
- `formal/FrontierResearch/SingleBlankSelect.lean`
- `formal/FrontierResearch/SingleBlankTrigger.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-single-blank.md`
- `notes/2026-12-14-single-blank.py`
- `notes/2026-12-14-single-route.md`
- `research/claims/C073.md`
- `research/questions/Q004.md`
- `research/registry.json`
- `results/single-blank.txt`
- `reviews/2026-12-14-single.md`
