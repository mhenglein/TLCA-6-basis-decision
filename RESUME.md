# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/7fca9e0ab6cafc6ea6b8f4392ed6e720b43002a9) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/19010fc72c4c0f9cf730907cd899974e81fa3938)

Main includes the verified work through `d928bf89d466fbd2c4942bf372dbd082f7a08c14` and supersedes the earlier draft for those results. This snapshot uses research revision `1978f35231d32d1057e9978931dbbb93bfea86ff` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C060 proves both restricted decisions including the positive powers case. Check C061 on first-argument words against explicit prefix-balance and residual-operand controls. Verify the new audit and registry. The general one-repeat problem remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `README.md`
- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleBalance.lean`
- `formal/FrontierResearch/SingleBare.lean`
- `formal/FrontierResearch/SingleClash.lean`
- `formal/FrontierResearch/SingleFreeze.lean`
- `formal/FrontierResearch/SingleHeat.lean`
- `formal/FrontierResearch/SingleHot.lean`
- `formal/FrontierResearch/SingleLastD.lean`
- `formal/FrontierResearch/SingleNaked.lean`
- `formal/FrontierResearch/SingleNetwork.lean`
- `formal/FrontierResearch/SingleSeal.lean`
- `formal/FrontierResearch/SingleSeed.lean`
- `formal/FrontierResearch/SingleSeen.lean`
- `formal/FrontierResearch/SingleStation.lean`
- `formal/FrontierResearch/SingleWord.lean`
- `formal/FrontierResearch/SingleWordTest.lean`
- `formal/FrontierResearch/SingleYield.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-single-even.md`
- `notes/2026-12-14-single-project.md`
- `notes/2026-12-14-single-route.md`
- `notes/2026-12-14-single-series.md`
- `notes/2026-12-14-single-word.md`
- `notes/2026-12-14-single-word.py`
- `research/claims/C061.md`
- `research/questions/Q004.md`
- `research/registry.json`
- `results/single-word.txt`
- `reviews/2026-12-14-single.md`
