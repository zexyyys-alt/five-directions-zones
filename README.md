# Spherical Zones, Gaussian Minima, and Kunisky's Volumetric Zone Conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25369114.svg)](https://doi.org/10.5281/zenodo.25369114)

**Author:** Armandas Holm  
**Permanent DOI:** https://doi.org/10.5281/zenodo.25369114

## Overview

This repository contains a mathematical manuscript and Lean 4 verification addressing Dmitriy Kunisky's conjectures in *A revision of Litvak's conjecture on Gaussian minima and a volumetric zone conjecture* ([arXiv:2605.02023](https://arxiv.org/abs/2605.02023)):

1. **Theorem A ($n \le 3$):** Complete proof of Kunisky's volumetric zone conjecture for $n \le 3$ zones in every ambient dimension $d \ge 2$ and every threshold $t$, resolving the revised Gaussian minima conjecture for $n \le 3$ at all thresholds and all positive moments $p > 0$.
2. **Theorems B & C (general $n \ge 3$):** Uniform local optimality of the regular pencil across all widths and dimensions; global optimality for sufficiently narrow zones ($t\sqrt{d}$ small), near the covering threshold $\sin(\pi/(2n))$, and for large Gaussian thresholds and high moments.
3. **Gaussian list decoding:** For $n = 2k + 1$ equal-energy messages and $k$ guesses, establishes local optimality of the regular $(2k+1)$-gon at all signal strengths, global optimality for $n = 3$ and for all sufficiently large signal strengths, and a certified hit-probability gap below $0.002314$ for $n = 5$, $k = 2$ at every signal strength.

The proofs were developed in collaboration with an AI research assistant (Astra/Codex). Key algebraic and analytic inequalities in the $n = 3$ proof and the plane-grouping reduction were independently machine-checked in Lean 4 / Mathlib with zero `sorry` and no custom axioms.

## Repository Contents

- `five_directions.tex` — LaTeX manuscript (`amsart`).
- `lean/FiveDirections.lean` — Lean 4.28.0 + Mathlib v4.28.0 verification of core algebraic and analytic inequalities.
- `.zenodo.json` — Archival citation metadata.

---
*Archived in the Age of Ahriman · Ahrimandas*
