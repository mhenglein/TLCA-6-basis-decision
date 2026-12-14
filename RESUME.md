# TLCA 6 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/c6da3d50ffb5f61c5dae4e1691f1a2e9e573c952) · [Coordination issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/cd42e0e072690041625c9195f8df01c08395067b)

Main now includes work through `9424db447e498757899e198dae4a77ef605c688d` and supersedes the earlier snapshot for that work. This draft uses source revision `df8fc0fe1588f43125fd329c11e439e23b7730c8` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Start with C057 on main. Check the later C058 syntax restrictions and its mixed Lean and ordinary proof against the exact replay. Verify the new Single modules separately, including any dependence on the ordinary positive construction.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `README.md`
- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleBuried.lean`
- `formal/FrontierResearch/SingleDirect.lean`
- `formal/FrontierResearch/SingleGrid.lean`
- `formal/FrontierResearch/SingleLine.lean`
- `formal/FrontierResearch/SingleList.lean`
- `formal/FrontierResearch/SingleRecognize.lean`
- `formal/FrontierResearch/SingleShield.lean`
- `formal/FrontierResearch/SingleSimple.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-single-direct.md`
- `notes/2026-12-14-single-direct.py`
- `notes/2026-12-14-single-route.md`
- `notes/2026-12-14-single.md`
- `research/INDEX.md`
- `research/claims/C038.md`
- `research/claims/C040.md`
- `research/claims/C042.md`
- `research/claims/C046.md`
- `research/claims/C057.md`
- `research/claims/C058.md`
- `research/questions/Q004.md`
- `research/questions/Q005.md`
- `research/registry.json`
- `results/single-axioms.txt`
- `results/single-direct.txt`
- `results/single-formal.txt`
- `results/single.json`
- `reviews/2026-12-14-single.md`
