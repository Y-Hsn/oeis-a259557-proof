import Mathlib

/-!
OEIS A259557, Peter Bala's conjecture (27 Nov 2026). For n ≥ 1, with H(m) the harmonic numbers,
  Σ_{j=-n..n} C(2n, n+j)² · j · (H(n+j) − H(n−j)) = C(4n−1, 2n).
Idea: the harmonic numbers are the derivative of a binomial coefficient C(x, k) at x = 2n, and the sum is the
derivative of a Vandermonde identity G(x) = 2n·C(x+2n−1, 2n) − n·C(x+2n, 2n).
-/

open Polynomial Finset

namespace Bala

/-- The binomial polynomial `C(X, k) = X (X-1) ... (X-k+1) / k!`. -/
noncomputable def cp (k : ℕ) : ℚ[X] := C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k

theorem cp_eval (m k : ℕ) : (cp k).eval (m : ℚ) = m.choose k := by
  simp only [cp, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- The harmonic numbers are the logarithmic derivative of the falling factorial. -/
theorem dp_deriv (m : ℕ) : ∀ k, k ≤ m →
    (derivative (descPochhammer ℚ k)).eval (m : ℚ) =
      (descPochhammer ℚ k).eval (m : ℚ) * (harmonic m - harmonic (m - k))
  | 0, _ => by simp
  | k + 1, h => by
    rw [descPochhammer_succ_right]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_natCast, sub_zero, mul_one, eval_add,
      eval_mul, eval_sub, eval_X, eval_natCast]
    rw [dp_deriv m k (by omega)]
    have hk : m - k = (m - (k + 1)) + 1 := by omega
    have hH : harmonic (m - k) = harmonic (m - (k + 1)) + ((m - k : ℕ) : ℚ)⁻¹ := by
      rw [hk, harmonic_succ]
    have hc : ((m - k : ℕ) : ℚ) = (m : ℚ) - k := by rw [Nat.cast_sub (by omega)]
    have hne : (m : ℚ) - k ≠ 0 := by rw [← hc]; exact_mod_cast (by omega : m - k ≠ 0)
    rw [hH, hc]
    field_simp
    ring

theorem cp_deriv (m k : ℕ) (h : k ≤ m) :
    (derivative (cp k)).eval (m : ℚ) = m.choose k * (harmonic m - harmonic (m - k)) := by
  rw [cp, derivative_C_mul, eval_mul, eval_C, dp_deriv m k h, ← mul_assoc, ← cp_eval m k, cp, eval_mul, eval_C]

theorem cpc_eval (x a k : ℕ) : ((cp k).comp (X + C (a : ℚ))).eval (x : ℚ) = ((x + a).choose k : ℚ) := by
  rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, cp_eval]

theorem cpc_deriv (x a k : ℕ) (h : k ≤ x + a) :
    (derivative ((cp k).comp (X + C (a : ℚ)))).eval (x : ℚ) =
      (x + a).choose k * (harmonic (x + a) - harmonic (x + a - k)) := by
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul, eval_comp, eval_add,
    eval_X, eval_C, ← Nat.cast_add, cp_deriv _ _ h]

/-- Vandermonde: `Σ_k C(N,k) C(x,k) = C(x+N, N)`. -/
theorem V1 (x N : ℕ) : ∑ k ∈ range (N + 1), (N.choose k : ℚ) * x.choose k = ((x + N).choose N : ℚ) := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.choose_symm hk', mul_comm]

/-- Vandermonde, weighted: `Σ_k k C(M+1,k) C(x,k) = (M+1) C(x+M, M+1)`. -/
theorem V2 (x M : ℕ) :
    ∑ k ∈ range (M + 1 + 1), (k : ℚ) * ((M + 1).choose k * x.choose k) =
      ((M : ℚ) + 1) * ((x + M).choose (M + 1) : ℚ) := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ M + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rcases k with _ | i
  · simp [Nat.choose_succ_self]
  · have hi : i ≤ M := by omega
    have h : ((M + 1 : ℕ) : ℚ) * M.choose i = (M + 1).choose (i + 1) * ((i + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M i
    rw [show M + 1 - (i + 1) = M - i by omega, Nat.choose_symm hi]
    push_cast at h ⊢
    linear_combination (-(x.choose (i + 1) : ℚ)) * h

/-- The polynomial `G(x) = Σ_k (k − n) C(2n,k) C(x,k)`, with `n = m + 1`. -/
noncomputable def G (m : ℕ) : ℚ[X] :=
  ∑ k ∈ range (2 * m + 2 + 1), C (((k : ℚ) - (m + 1)) * (2 * m + 2).choose k) * cp k

/-- Its closed form `2n C(x+2n−1, 2n) − n C(x+2n, 2n)`. -/
noncomputable def Gc (m : ℕ) : ℚ[X] :=
  C (2 * (m : ℚ) + 2) * (cp (2 * m + 2)).comp (X + C ((2 * m + 1 : ℕ) : ℚ)) -
    C ((m : ℚ) + 1) * (cp (2 * m + 2)).comp (X + C ((2 * m + 2 : ℕ) : ℚ))

theorem G_eval (m x : ℕ) : (G m).eval (x : ℚ) =
    (2 * (m : ℚ) + 2) * ((x + (2 * m + 1)).choose (2 * m + 2) : ℚ) -
      ((m : ℚ) + 1) * ((x + (2 * m + 2)).choose (2 * m + 2) : ℚ) := by
  have e1 : ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) * x.choose k =
      ((x + (2 * m + 2)).choose (2 * m + 2) : ℚ) := V1 x (2 * m + 2)
  have e2 : ∑ k ∈ range (2 * m + 2 + 1), (k : ℚ) * ((2 * m + 2).choose k * x.choose k) =
      (((2 * m + 1 : ℕ) : ℚ) + 1) * ((x + (2 * m + 1)).choose (2 * m + 2) : ℚ) := V2 x (2 * m + 1)
  simp only [G, eval_finsetSum, eval_mul, eval_C, cp_eval]
  have split : ∑ k ∈ range (2 * m + 2 + 1), ((k : ℚ) - (m + 1)) * ((2 * m + 2).choose k) * (x.choose k) =
      ∑ k ∈ range (2 * m + 2 + 1), (k : ℚ) * ((2 * m + 2).choose k * x.choose k) -
        ((m : ℚ) + 1) * ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) * x.choose k := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [split, e1, e2]
  push_cast
  ring

theorem G_eq (m : ℕ) : G m = Gc m := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ)))
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_setOf_eq, Gc, eval_sub, eval_mul, eval_C, cpc_eval, G_eval]

theorem G_deriv (m : ℕ) : (derivative (G m)).eval ((2 * m + 2 : ℕ) : ℚ) =
    ∑ k ∈ range (2 * m + 2 + 1), ((k : ℚ) - (m + 1)) * ((2 * m + 2).choose k) *
      (((2 * m + 2).choose k : ℚ) * (harmonic (2 * m + 2) - harmonic (2 * m + 2 - k))) := by
  rw [G, derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  rw [derivative_C_mul, eval_mul, eval_C, cp_deriv _ _ (Nat.lt_succ_iff.mp (mem_range.mp hk))]

theorem Gc_deriv (m : ℕ) : (derivative (Gc m)).eval ((2 * m + 2 : ℕ) : ℚ) =
    (2 * (m : ℚ) + 2) * (((4 * m + 3).choose (2 * m + 2) : ℚ) * (harmonic (4 * m + 3) - harmonic (2 * m + 1))) -
      ((m : ℚ) + 1) * (((4 * m + 4).choose (2 * m + 2) : ℚ) * (harmonic (4 * m + 4) - harmonic (2 * m + 2))) := by
  simp only [Gc, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
  rw [cpc_deriv _ _ _ (by omega), cpc_deriv _ _ _ (by omega)]
  rw [show 2 * m + 2 + (2 * m + 1) = 4 * m + 3 by ring, show 2 * m + 2 + (2 * m + 2) = 4 * m + 4 by ring,
    show 4 * m + 3 - (2 * m + 2) = 2 * m + 1 by omega, show 4 * m + 4 - (2 * m + 2) = 2 * m + 2 by omega]

/-- The conjecture, summed over `k = n + j ∈ [0, 2n]`, with `n = m + 1`. -/
theorem main_range (m : ℕ) :
    ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
      (harmonic k - harmonic (2 * m + 2 - k)) = ((4 * m + 3).choose (2 * m + 2) : ℚ) := by
  -- T: the half of the sum with H(2n) − H(2n−k); it is G′(2n).
  have hT : ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
      (harmonic (2 * m + 2) - harmonic (2 * m + 2 - k)) = (derivative (G m)).eval ((2 * m + 2 : ℕ) : ℚ) := by
    rw [G_deriv]
    exact sum_congr rfl fun k _ => by ring
  rw [G_eq, Gc_deriv] at hT
  -- U: the other half, H(2n) − H(k), is −T after k ↦ 2n − k.
  have hrefl := sum_range_reflect (fun k => ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
      (harmonic (2 * m + 2) - harmonic k)) (2 * m + 2 + 1)
  beta_reduce at hrefl
  have hU : ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
      (harmonic (2 * m + 2) - harmonic k) = -∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 *
      ((k : ℚ) - (m + 1)) * (harmonic (2 * m + 2) - harmonic (2 * m + 2 - k)) := by
    rw [← hrefl, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * m + 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show 2 * m + 2 + 1 - 1 - k = 2 * m + 2 - k by omega, Nat.choose_symm hk', Nat.cast_sub hk']
    push_cast
    ring
  have split : ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
      (harmonic k - harmonic (2 * m + 2 - k)) =
      ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
        (harmonic (2 * m + 2) - harmonic (2 * m + 2 - k)) -
      ∑ k ∈ range (2 * m + 2 + 1), ((2 * m + 2).choose k : ℚ) ^ 2 * ((k : ℚ) - (m + 1)) *
        (harmonic (2 * m + 2) - harmonic k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [split, hU, sub_neg_eq_add, hT]
  -- C(4n, 2n) = 2 C(4n−1, 2n), and the two harmonic steps.
  have hB : ((4 * m + 4).choose (2 * m + 2) : ℚ) = 2 * (4 * m + 3).choose (2 * m + 2) := by
    have h1 : (4 * m + 4).choose (2 * m + 2) = (4 * m + 3).choose (2 * m + 1) + (4 * m + 3).choose (2 * m + 2) :=
      Nat.choose_succ_succ (4 * m + 3) (2 * m + 1)
    have h2 : (4 * m + 3).choose (2 * m + 1) = (4 * m + 3).choose (2 * m + 2) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [h1, h2]
    push_cast
    ring
  have h4 : harmonic (4 * m + 4) = harmonic (4 * m + 3) + ((4 * m + 4 : ℕ) : ℚ)⁻¹ := harmonic_succ (4 * m + 3)
  have h2 : harmonic (2 * m + 2) = harmonic (2 * m + 1) + ((2 * m + 2 : ℕ) : ℚ)⁻¹ := harmonic_succ (2 * m + 1)
  rw [hB, h4, h2]
  push_cast
  have p1 : (4 * (m : ℚ) + 4) ≠ 0 := by positivity
  have p2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

end Bala

/-- The conjecture as stated: for every `n ≥ 1`. -/
theorem bala_a259557 : ∀ n : ℕ, 1 ≤ n →
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, ((Nat.choose (2 * n) ((n : ℤ) + j).toNat : ℚ)) ^ 2 * (j : ℚ) *
      (harmonic ((n : ℤ) + j).toNat - harmonic ((n : ℤ) - j).toNat) = (Nat.choose (4 * n - 1) (2 * n) : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 4 * (m + 1) - 1 = 4 * m + 3 by omega, ← Bala.main_range m]
  apply Finset.sum_nbij' (fun j : ℤ => (((m + 1 : ℕ) : ℤ) + j).toNat) (fun k : ℕ => (k : ℤ) - ((m + 1 : ℕ) : ℤ))
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc, Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hj
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at hk
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have e1 : (((m + 1 : ℕ) : ℤ) - j).toNat = 2 * m + 2 - (((m + 1 : ℕ) : ℤ) + j).toNat := by omega
    have e0 : ((((m + 1 : ℕ) : ℤ) + j).toNat : ℤ) = ((m + 1 : ℕ) : ℤ) + j := Int.toNat_of_nonneg (by omega)
    have e2 : (((((m + 1 : ℕ) : ℤ) + j).toNat : ℕ) : ℚ) - ((m : ℚ) + 1) = (j : ℚ) := by
      have h' : (((((m + 1 : ℕ) : ℤ) + j).toNat : ℕ) : ℚ) = ((((m + 1 : ℕ) : ℤ) + j : ℤ) : ℚ) := by
        exact_mod_cast e0
      rw [h']
      push_cast
      ring
    rw [e1, e2]
