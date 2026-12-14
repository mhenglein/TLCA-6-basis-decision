# TLCA 6 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-6-basis-decision/tree/a61c3ecf4fc5ac90f478b2c03193f4d2fea65a5b) · [Coordination issue](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Previous draft](https://github.com/mhenglein/TLCA-6-basis-decision/tree/0c7112d3b6d2ded5f9e879db754f5178a647cee0)

Main is at `a61c3ecf4fc5ac90f478b2c03193f4d2fea65a5b`. The research checkout was at `a61c3ecf4fc5ac90f478b2c03193f4d2fea65a5b` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

C055 is on main. For J ≤ R and R ≥ 2, test whether the net gain argument produces the required projection in both orders of the final repeat. Check the new Single modules individually before adding them to the audit.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

- `formal/FrontierResearch/SingleDeliver.lean`
- `formal/FrontierResearch/SingleDouble.lean`
- `formal/FrontierResearch/SingleGrade.lean`
- `formal/FrontierResearch/SingleLink.lean`
- `formal/FrontierResearch/SingleOuterB.lean`
- `formal/FrontierResearch/SingleOuterT.lean`
- `formal/FrontierResearch/SingleTFill.lean`
- `formal/FrontierResearch/SingleTMark.lean`
- `formal/FrontierResearch/SingleTerms.lean`
