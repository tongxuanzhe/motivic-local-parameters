import PrimeBinomial
import Mathlib.NumberTheory.Chebyshev

noncomputable section
set_option autoImplicit false
open ArithmeticFunction Finset Chebyshev
namespace ParityPrime

lemma mass_upper (n : ℕ) : mass n ≤ 2 * n := by
  have h := (int_bounds n).2
  have a := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
    (Nat.cast_nonneg (α := ℝ) n)
  linarith

lemma mass_ioc (n : ℕ) : mass n = ∑ d ∈ Ioc 0 n, Λ d * mask n d := by
  have h : range (n+1) = insert 0 (Ioc 0 n) := by
    ext d
    simp
  rw [mass, h, sum_insert (by simp)]
  simp

theorem psi_step (n : ℕ) : ψ (n:ℝ) ≤ ψ ((n/2 : ℕ) : ℝ) + mass n := by
  have ha : ψ (n:ℝ) = ψ ((n/2 : ℕ) : ℝ) + ∑ d ∈ Ioc (n/2) n, Λ d := by
    rw [psi, psi, Nat.floor_natCast, Nat.floor_natCast,
      ← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le (n/2)) (Nat.div_le_self n 2)]
  rw [ha, mass_ioc]
  apply add_le_add_right
  calc
    _ = ∑ d ∈ Ioc (n/2) n, Λ d * mask n d := by
      apply sum_congr rfl
      intro d hd
      rw [mem_Ioc] at hd
      rw [mask_last hd.2 (by omega), mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
          fun d _ _ => mul_nonneg vonMangoldt_nonneg (mask_bounds _ _).1

theorem psi_linear (n : ℕ) : ψ (n:ℝ) ≤ 4 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have h := ih (n/2) (by omega)
    have hd : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (n/2) ≤ n by omega)
    linarith [psi_step n, mass_upper n]

lemma log_shift {p n : ℕ} (hp : p.Prime) (hn : p ≤ n) :
    Nat.log p n ≤ 1 + 2 * Nat.log p n.sqrt := by
  have hn' : 0 < n := hp.pos.trans_le hn
  have hs : n.sqrt ≠ 0 := by
    have : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by norm_num; omega)
    omega
  have h : Nat.log p n / 2 ≤ Nat.log p n.sqrt := by
    refine (Nat.le_log_iff_pow_le hp.one_lt hs).mpr ?_
    rw [Nat.le_sqrt', ← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (show Nat.log p n / 2 * 2 ≤ Nat.log p n by omega)).trans
       (Nat.pow_log_le_self _ hn'.ne')
  omega

lemma psi_wide (m n : ℕ) (h : m ≤ n) :
    ψ (m:ℝ) = ∑ p ∈ Nat.primesLE n, (Nat.log p m : ℝ) * Real.log p := by
  rw [psi_eq_sum_mul_log_prime]
  apply sum_subset
  · intro p hp
    simp only [Nat.mem_primesLE] at *
    grind
  · intro p hp hq
    have hm : m < p := by
      simp only [Nat.mem_primesLE] at *
      grind
    rw [Nat.log_of_lt hm]
    simp

theorem extra_powers (n : ℕ) : ψ (n:ℝ) - θ (n:ℝ) ≤ 8 * (n.sqrt:ℝ) := by
  have key : ψ (n:ℝ) ≤ θ (n:ℝ) + 2 * ψ (n.sqrt:ℝ) := by
    rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log,
        psi_wide _ n (Nat.sqrt_le_self n), mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp' := Nat.prime_of_mem_primesLE hp
    have h : (Nat.log p n : ℝ) ≤ 1 + 2 * (Nat.log p n.sqrt : ℝ) := by
      exact_mod_cast log_shift hp' (Nat.le_of_mem_primesLE hp)
    have hpos := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_le)
    linarith [mul_le_mul_of_nonneg_right h hpos]
  linarith [psi_linear n.sqrt]

#print axioms mass_upper
#print axioms psi_linear
#print axioms extra_powers
end ParityPrime
