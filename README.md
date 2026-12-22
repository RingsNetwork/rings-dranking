# DRanking: Paper, Lean 4 Formalization & Simulations

Formal specification, Lean 4 (`v4.24.0` + Mathlib) proofs, numerical simulations, and LaTeX source for *The DRanking Protocol: Self-Retaining Trust Propagation for Consensus-Free P2P Reputation*.

## Repository Layout

- `paper/` — LaTeX source (`dranking.tex`, `dranking.bib`). Build PDF with `make pdf`.
- `DRanking.lean`, `DRanking/` — Lean 4 formalization (zero `sorry`, compiles cleanly with `-DwarningAsError=true`):
  - `DRanking/TrustAlgebra.lean` — Baseline memoryless update, mass conservation, and single-epoch wipeout proof.
  - `DRanking/Counterexamples.lean` — Baseline Sybil step and sub-stochastic mass-evaporation counterexample (`9/19 > 1/3`).
  - `DRanking/DampedTrust.lean` — Seed-redirect damped trust operator and invariants.
  - `DRanking/Slashing.lean` — Local blocklist revocation and surviving-anchor renormalization.
  - `DRanking/SelfRetaining.lean` — Self-retaining damped trust operator, unit mass conservation, empty-epoch retention, conditional fractional Sybil bound, fixed-matrix $\ell_1$ contraction, conditional input-perturbation stability, and blocklisted self-retaining revocation.
  - `DRanking/FixedPoint.lean` — Floor-quantization relative-share counterexample and single-step output quantization bound.
- `sim/` — Zero-dependency Python 3 simulation suite (`sim/dranking_sim.py`) reproducing all paper tables (`sim/out/*.csv`). Run with `make sim`.

## Quick Start

```bash
make lean   # Build and verify all Lean 4 proofs
make sim    # Run deterministic numerical simulations
make pdf    # Compile paper/dranking.pdf via latexmk
```
