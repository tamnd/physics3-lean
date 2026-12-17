# Changelog

All notable changes to physics3-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

### Added

- The label kinds `law`, `mod` and `der` of the handbook for the attribute `book`, next to the kinds of math3-lean.
- The library `M1` (M1 Mechanics) with chapter 4: the solution of the equation of motion of the harmonic oscillator, tied to the Physlib statement, and the dimension of its angular frequency.

### Changed

- `checkimports` checks `Exercises` and `Solutions` once one of them has a library block or a folder, as `scripts/ci.sh` does, not once the first volume has a library.

## v0.0.1 (2026-12-17)

### Added

- The Lake package `Physics3` on Lean `v4.36.0`, Mathlib `v4.36.0` and Physlib `v4.36.0` (commit `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`), with the same toolchain and Mathlib commit as math3-lean.
- `Physics3Core` with the attribute `book`, which ties a declaration to a label of the handbook.
- The programs `bookexport` (writes `book.json`, with the pins of Lean, Mathlib and Physlib), `checkaxioms` and `checkimports`, copied from math3-lean.
- `volumes.json` with the 12 shelves and the 181 volumes of the roadmap of the handbook, and their prerequisites. `checkimports` checks the shelves, the graph and the libraries of the volumes, allows narrow imports of Physlib and QuantumInfo, and rejects `PhyslibAlpha` and a folder that is not a volume.
- `Physics3Test`: the tests of the attribute `book`, the golden fixture of `bookexport`, and the tie `prop:work-energy-dimension` to the dimensions of Physlib, with its golden file.
- `scripts/ci.sh`, which runs all checks in order.
- The workflow `.github/workflows/ci.yml`, which runs `scripts/ci.sh` on each push to `main` and each pull request, with read-only permissions, actions pinned by commit, one run per branch, the Mathlib cache and a cache of the Physlib build. Dependabot updates the actions each week.
