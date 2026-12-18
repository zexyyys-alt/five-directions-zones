# Spherical Zones, Gaussian Minima, and Kunisky's Volumetric Zone Conjecture

Author: **Armandas Holm** (developed in collaboration with Astra/Codex; core algebraic and analytic inequalities independently machine-checked in Lean 4 / Mathlib).

## Main Results
Addresses Dmitriy Kunisky's May 2026 paper *A revision of Litvak's conjecture on Gaussian minima and a volumetric zone conjecture* ([arXiv:2605.02023](https://arxiv.org/abs/2605.02023)):
1. **Theorem A ($n \le 3$):** Complete proof of Kunisky's volumetric zone conjecture for $n \le 3$ zones in every ambient dimension $d \ge 2$ and every threshold $t$, resolving the revised Gaussian minima conjecture for $n \le 3$ at all thresholds and all positive moments $p > 0$.
2. **Theorems B & C (general $n \ge 3$):** Uniform local optimality of the regular pencil across all widths and dimensions; global optimality for sufficiently narrow zones ($t\sqrt{d}$ small), near the covering threshold $\sin(\pi/(2n))$, and for large Gaussian thresholds and high moments.
3. **Gaussian list decoding:** For $n = 2k + 1$ messages and $k$ guesses, proves local optimality of the regular $(2k+1)$-gon at all signal strengths, global optimality for $n = 3$ and for all sufficiently large signal strengths, and a certified hit-probability gap below $0.002314$ for $n = 5$, $k = 2$ at every signal strength.

## Contents
- `five_directions.tex` — Clean pure-math `amsart` LaTeX manuscript.
- `lean/FiveDirections.lean` — Lean 4.28.0 + Mathlib v4.28.0 verification of key algebraic/analytic inequalities (zero `sorry`, zero custom axioms).
- `.zenodo.json` — Zenodo metadata for DOI minting under Armandas Holm.

## Email to Dmitriy Kunisky (Send AFTER Zenodo DOI is live)
- **To:** `kunisky@jhu.edu`, `dkunisk1@jhu.edu`
- **Subject:** `Proof of the n = 3 case and local/asymptotic optimality for your volumetric zone conjecture (arXiv:2605.02023)`

> Dear Professor Kunisky,
>
> While working on a Gaussian list-decoding problem with an AI research assistant (Astra/Codex), we found a proof of your volumetric zone conjecture (arXiv:2605.02023) for n <= 3 in every dimension d >= 2 and every threshold t (resolving the revised Gaussian minima conjecture for n <= 3 at all thresholds and positive moments), together with uniform local optimality across all widths and dimensions and global optimality in the thin-zone, near-covering, and high-moment regimes for any fixed n >= 3.
>
> Key algebraic and analytic inequalities in the n = 3 proof and the plane-grouping reduction have been machine-checked in Lean 4 / Mathlib.
>
> Timestamped preprint (Zenodo DOI): [ZENODO DOI]
> Repository (LaTeX + Lean 4): https://github.com/zexyyys-alt/five-directions-zones
>
> I would be grateful to hear whether these partial results are still open and whether you have any feedback.
>
> Best regards,
> Armandas Holm
