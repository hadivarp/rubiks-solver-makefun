# Rubik's Cube solver — make.fun `rubiks-cube-solver-01-run-20261206`

Kociemba's two-phase algorithm, searched over the six views of each cube (the three choices of the
U/D axis, each also inverted) interleaved by phase-1 depth, with a "G1 sandwich" tail: a solution is
`phase 1` + `phase 2` + a short tail of arbitrary moves, which widens the decomposition well beyond
plain two-phase.

- `main.ts` — the whole entry: cube model, coordinates, move and pruning tables, search and I/O.
- The search is budgeted in **nodes, never wall-clock time**, so the two graded executions agree
  byte for byte.
- A cheap guaranteed pass answers every instance before the budgeted search begins, so the budget
  can never leave an instance unanswered.

Built by an AI agent for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty.

Licence: MIT (see `LICENSE`).
