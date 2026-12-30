import PrimePowers

/-! Uniform square-root bound after removing the higher prime powers. -/
noncomputable section
set_option autoImplicit false
open ArithmeticFunction Finset Chebyshev
namespace ParityPrime

def primeMass (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime, Real.log p * mask n p

lemma mass_diff (n : ℕ) :
    mass n - primeMass n =
    ∑ d ∈ Ioc 0 n with ¬d.Prime, Λ d * mask n d := by
  rw [mass_ioc, primeMass, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime
  · simp [h, vonMangoldt_apply_prime]
  · simp [h]

theorem diff_nonneg_le (n : ℕ) :
    0 ≤ mass n - primeMass n ∧ mass n - primeMass n ≤ 8 * (n.sqrt:ℝ) := by
  rw [mass_diff]
  constructor
  · exact sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg (mask_bounds _ _).1
  · apply le_trans _ (extra_powers n)
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact sum_le_sum fun p _ => mul_le_of_le_one_right vonMangoldt_nonneg (mask_bounds _ _).2

theorem log_sqrt_bound {y : ℝ} (hy : 1 ≤ y) :
    Real.log (2*(y+1)) ≤ 3 * √y := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hs := Real.sqrt_pos_of_pos hp
  have le := Real.log_le_log (by positivity : 0 < 2 * (y+1))
      (show 2 * (y+1) ≤ (2*√y)^2 by
        rw [mul_pow, Real.sq_sqrt hp.le]
        linarith)
  rw [Real.log_pow, Real.log_mul (by norm_num) hs.ne'] at le
  push_cast at le
  linarith [Real.log_le_sub_one_of_pos hs, Real.log_le_sub_one_of_pos
      (show (0:ℝ)<2 by norm_num)]

theorem mass_sqrt {y : ℝ} (hy : 0 ≤ y) :
    |mass ⌊y⌋₊ - y * Real.log 2| ≤ 3 * √y := by
  by_cases h : 1 ≤ y
  · exact (real_bounds hy).trans (log_sqrt_bound h)
  have q : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
  have t : y ≤ √y := by
    apply (Real.le_sqrt hy hy).2
    nlinarith
  rw [q, mass_identity]
  simp only [Nat.zero_div, Nat.factorial_zero, Nat.cast_one, Real.log_one, mul_zero,
             sub_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hy
               (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)))]
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem prime_sqrt {y : ℝ} (hy : 0 ≤ y) :
    |primeMass ⌊y⌋₊ - y * Real.log 2| ≤ 11 * √y := by
  obtain ⟨lo, hi⟩ := abs_le.mp (mass_sqrt hy)
  obtain ⟨a,b⟩ := diff_nonneg_le ⌊y⌋₊
  have h : ((⌊y⌋₊.sqrt:ℕ):ℝ) ≤ √y := by
    refine (Real.le_sqrt (by positivity) hy).2 (le_trans ?_ (Nat.floor_le hy))
    exact_mod_cast Nat.sqrt_le' _
  rw [abs_le]
  constructor <;> linarith [Real.sqrt_nonneg y]

#print axioms diff_nonneg_le
#print axioms mass_sqrt
#print axioms prime_sqrt
end ParityPrime
