# TLCA 6 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/0c0b348fff58522f87c2afdf84375926ce5701bf) · [Research issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous snapshot](https://github.com/mhenglein/TLCA-6-basis-decision/tree/1883274b034b4e8a54df0ca29dccd3dd629a81f1)

Main includes the verified work through `f6186e5f3f3289715e7216ca27a71a0ffcba4147` and supersedes the earlier draft for those results. This snapshot uses research revision `f6186e5f3f3289715e7216ca27a71a0ffcba4147`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

C064 excludes a solitary last D before the final run of L letters. For the multiple-D case of C065 test the proposed gain construction for 1 ≤ d ≤ r. Check the word hypotheses before adding it to the main inventory. Q004 and Q005 remain open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/SingleWordAdjust.lean`
- `formal/FrontierResearch/SingleWordConfig.lean`
- `formal/FrontierResearch/SingleWordCut.lean`
- `formal/FrontierResearch/SingleWordList.lean`
- `formal/FrontierResearch/SingleWordPayload.lean`
- `formal/FrontierResearch/SingleWordPhase.lean`
- `formal/FrontierResearch/SingleWordPrescribe.lean`
- `formal/FrontierResearch/SingleWordSelector.lean`
- `notes/2026-12-14-single-route.md`
