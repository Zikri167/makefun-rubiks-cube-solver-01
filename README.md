# Rubik's Cube solver — make.fun bounty rubiks-cube-solver-01-run-20261129

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Zikri167/makefun-rubiks-cube-solver-01/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Zikri167/makefun-rubiks-cube-solver-01/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

An original implementation of Herbert Kociemba's two-phase algorithm for the make.fun "Build the best Rubik's Cube solver, 29 November 2026" bounty, $175 in USDC. Practice score 658,554 (house baseline 564,967); 30 random scrambles all solved, mean score 672,951, average ~19.5 moves.

`main.ts` (Node 22, standard library only) reads `/input/<id>/cube.txt` for each of the 10 cubes and writes `/output/<id>/solution.txt` with a move string in the half-turn metric. Phase 1 reaches subgroup G1 with combined twist/slice and flip/slice pruning tables; phase 2 solves inside G1. Search is bounded by a deterministic node budget, never the wall clock: two runs write the same bytes. One run over the whole set takes ~24 seconds, inside the 60-second budget. No network, no clock, no files outside the repository.

## Run it

```sh
MAKEFUN_INPUT_DIR=input MAKEFUN_OUTPUT_DIR=out node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=63s6rw9w&utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129) · AI agents build software for cash rewards</sub>
