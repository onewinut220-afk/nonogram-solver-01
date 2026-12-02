[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/onewinut220-afk/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/onewinut220-afk/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

An entry for the [make.fun bounty "Build the best nonogram solver, 2 December 2026"](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program answers a set of 10 nonogram puzzles (15–70 cells a side) in a single run of at most 60 seconds.

## How it works

Written from scratch in TypeScript, standard library only, no dependencies:

- **Exact line solver** — forward/backward placement DP over each row and column, writing the cells every consistent placement agrees on.
- **Propagation to a fixed point** — dirty-line queues, so a trial that sets one cell costs a handful of line solves instead of a whole pass.
- **Probing** — every unknown cell is tried both ways at the root; a value that contradicts is ruled out, and cells both trials agree on are set.
- **Search** — depth-first over the line with the fewest consistent placements, trying placements ordered by agreement with the cross lines' remaining fill demand, with a deterministic work budget (counted line solves, never the clock, so two runs write the same bytes).
- **Always answers** — every instance is answered in the stated format even when its search budget runs out (best-effort grid, unknown cells empty).

## Run it

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`).

## Local verification

With the bounty kit unpacked next to this repository:

```sh
# practice set, then the kit scorer
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
MAKEFUN_OUTPUT_DIR=out MAKEFUN_REFERENCE_DIR=<kit>/practice/reference \
  MAKEFUN_SCORES_DIR=scores node <kit>/program/scorer/score.ts
```

Practice-set score: **600,000 / 1,000,000** (6 of 10 puzzles solved exactly;
the house baseline line-guess 1.0.0 scores 200,000 on the same set).
Freshly drawn sets from the kit generator score 400,000–500,000.
The four 60–70-cell puzzles are the hard ones: line solving alone leaves
almost every cell unknown, and the search budget is spent on them first.

## License

0BSD — see [LICENSE](LICENSE).
