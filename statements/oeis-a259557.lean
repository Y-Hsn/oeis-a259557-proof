import Mathlib

/-!
# OEIS A259557: a harmonic-number identity for squared central binomial coefficients

Source: https://oeis.org/A259557
Credit: Peter Bala

H(m) = 1 + 1/2 + ... + 1/m is the m-th harmonic number.
Conjecture: for n ≥ 1, Σ_{j=-n..n} C(2n, n+j)^2 * j * (H(n+j) - H(n-j)) = C(4n-1, 2n).
Conventions: j runs over the integers from -n to n; n+j and n-j are read as natural numbers (both lie in [0, 2n]).
-/

namespace OMA.S_oeis_a259557

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, ((Nat.choose (2 * n) ((n : ℤ) + j).toNat : ℚ)) ^ 2 * (j : ℚ) *
      (harmonic ((n : ℤ) + j).toNat - harmonic ((n : ℤ) - j).toNat) = (Nat.choose (4 * n - 1) (2 * n) : ℚ) := by
  sorry

end OMA.S_oeis_a259557
