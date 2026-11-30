# OEIS A259557: Peter Bala's harmonic sum identity

Human and Lean 4 proofs of Peter Bala's conjecture (27 Nov 2026, OEIS A259557): for every integer $n \ge 1$, with $H_m = \sum_{i=1}^m \frac{1}{i}$ and $H_0 = 0$:

$$\sum_{j=-n}^{n}\binom{2n}{n+j}^2 j\,(H_{n+j}-H_{n-j}) = \binom{4n-1}{2n}$$

## Files

- `PROOF.md`: 5-step human proof via index folding, the derivative of $\binom{x}{k}$ at $x = 2n$, and Chu–Vandermonde.
- `Bala.lean`: standalone Mathlib Lean 4 proof (`Bala.bala_a259557`).
- `statements/oeis-a259557.lean` and `proofs/oeis-a259557.lean`: lefttosolve-shaped statement and `OMA.solution` theorem.
- `check_identity.py`: exact rational (`fractions.Fraction`) verification for $1 \le n \le 40$.

## Verification

- Checked with Lean 4.33.1 and the Mathlib pinned by `formal-conjectures` commit `9097e2f`: `Bala.bala_a259557` compiled in ~1m 15s and `OMA.solution` in ~46s, both depending only on standard axioms `[propext, Classical.choice, Quot.sound]` (no `sorry`).
- `check_identity.py` passes exact arithmetic checks for all $1 \le n \le 40$.

License: Apache-2.0.
