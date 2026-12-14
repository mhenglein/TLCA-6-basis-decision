# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/58edd057e9a97490fea36dae5fd4409531ff930c) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/231cf68049c0eade7381178e3d55b7aa530945ff)

Main includes the verified work through `4630f73da74ed102490d344b521bc7411fd99be3` and supersedes the earlier draft for those results. This snapshot uses research revision `63c041cac0d1d584231360393f17ee02c1b861a0`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C074 covers the zero-leading case with two or more trailing copies. Verify the proposed test at one trailing copy in C075 with a fresh audit, the unit and sole controls and the complete registry. Arbitrary one-repeat trees remain open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleSoleApply.lean`
- `formal/FrontierResearch/SingleSoleBase.lean`
- `formal/FrontierResearch/SingleSoleCorrect.lean`
- `formal/FrontierResearch/SingleSoleCriterion.lean`
- `formal/FrontierResearch/SingleSoleFire.lean`
- `formal/FrontierResearch/SingleSoleGain.lean`
- `formal/FrontierResearch/SingleSoleLast.lean`
- `formal/FrontierResearch/SingleSolePair.lean`
- `formal/FrontierResearch/SingleSolePut.lean`
- `formal/FrontierResearch/SingleSoleShift.lean`
- `formal/FrontierResearch/SingleSoleStages.lean`
- `formal/FrontierResearch/SingleSoleTriple.lean`
- `formal/FrontierResearch/SingleUnitAction.lean`
- `formal/FrontierResearch/SingleUnitApply.lean`
- `formal/FrontierResearch/SingleUnitBase.lean`
- `formal/FrontierResearch/SingleUnitDecision.lean`
- `formal/FrontierResearch/SingleUnitEntries.lean`
- `formal/FrontierResearch/SingleUnitFill.lean`
- `formal/FrontierResearch/SingleUnitFlow.lean`
- `formal/FrontierResearch/SingleUnitFrame.lean`
- `formal/FrontierResearch/SingleUnitFront.lean`
- `formal/FrontierResearch/SingleUnitLayout.lean`
- `formal/FrontierResearch/SingleUnitLetters.lean`
- `formal/FrontierResearch/SingleUnitLong.lean`
- `formal/FrontierResearch/SingleUnitLongReset.lean`
- `formal/FrontierResearch/SingleUnitSelect.lean`
- `formal/FrontierResearch/SingleUnitShort.lean`
- `formal/FrontierResearch/SingleUnitShortReset.lean`
- `formal/FrontierResearch/SingleUnitStart.lean`
- `formal/FrontierResearch/SingleUnitSwitch.lean`
- `formal/FrontierResearch/SingleUnitTable.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-single-route.md`
- `notes/2026-12-14-single-sole-controls.py`
- `notes/2026-12-14-single-unit-controls.py`
- `notes/2026-12-14-single-unit.md`
- `notes/2026-12-14-single-unit.py`
- `research/claims/C075.md`
- `research/questions/Q004.md`
- `research/registry.json`
- `results/single-sole-controls.txt`
- `results/single-unit-controls.txt`
- `results/single-unit.txt`
- `reviews/2026-12-14-single.md`
