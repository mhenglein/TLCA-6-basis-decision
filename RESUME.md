# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/c9a6b34286ce81480cc60affbd4293cf01c04ab1) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/8eb1c706a9787686e218c3555c20a8d27e3a52d6)

Main includes the verified work through `bfb22f995c2e2c85b8046b3d13e816da84a7f535` and supersedes the earlier draft for those results. This snapshot uses research revision `95d0aac064a0bb375e942438534c4735ab53ae04`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test the selected-path exclusion and perfect-factor decision against the shadow controls. Audit the added theorem dependencies and check C078 before any release. General one-repeat trees remain open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/SingleFollow.lean`
- `formal/FrontierResearch/SingleFollowHead.lean`
- `formal/FrontierResearch/SingleShadowAsk.lean`
- `formal/FrontierResearch/SingleShadowBase.lean`
- `formal/FrontierResearch/SingleShadowDecision.lean`
- `formal/FrontierResearch/SingleShadowFirst.lean`
- `formal/FrontierResearch/SingleShadowLists.lean`
- `formal/FrontierResearch/SingleShadowRho.lean`
- `formal/FrontierResearch/SingleShadowSound.lean`
- `formal/FrontierResearch/SingleShadowSquare.lean`
- `formal/FrontierResearch/SingleShadowTest.lean`
- `formal/README.md`
- `formal/audit.json`
- `notes/2026-12-14-single-route.md`
- `notes/2026-12-14-single-shadow.md`
- `notes/2026-12-14-single-shadow.py`
- `research/claims/C077.md`
- `research/claims/C078.md`
- `research/questions/Q004.md`
- `results/single-shadow.txt`
- `reviews/2026-12-14-single.md`
