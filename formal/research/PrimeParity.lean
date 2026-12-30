import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The parity coefficients and the exact factorial identity. -/
noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction
namespace ParityPrime

def bit (n : ℕ) : ℝ := (n : ℝ) - 2 * ↑(n / 2)
def mask (n d : ℕ) : ℝ := bit (n / d)

theorem bit_eq (n : ℕ) : bit n = ↑(n % 2) := by
  unfold bit
  rw [sub_eq_iff_eq_add]
  exact_mod_cast (Nat.mod_add_div n 2).symm

theorem mask_bounds (n d : ℕ) : 0 ≤ mask n d ∧ mask n d ≤ 1 := by
  rw [mask, bit_eq]
  constructor
  · positivity
  · exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))

theorem mask_last {n d : ℕ} (h : d ≤ n) (h' : n < 2 * d) : mask n d = 1 := by
  have hd : 0 < d := by omega
  have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have h2 : n / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr h'
  rw [mask, show n / d = 1 by omega, bit_eq]
  norm_num

theorem div_count (n d : ℕ) :
    (↑(n / d) : ℝ) = ∑ e ∈ range n, if d ∣ e + 1 then (1 : ℝ) else 0 := by
  rw [← Nat.card_multiples, ← sum_filter]
  simp

theorem log_fac (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ e ∈ range n, Real.log (↑(e+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hp, ih,
      sum_range_succ, add_comm]

theorem log_fac_div {n m : ℕ} (h : n ≤ m) :
    ∑ d ∈ range (m+1), Λ d * (↑(n / d) : ℝ) = Real.log (n.factorial : ℝ) := by
  simp_rw [div_count, mul_sum]
  rw [sum_comm, log_fac]
  refine sum_congr rfl fun e he => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have he' := mem_range.mp he
  have eq : {d ∈ range (m+1) | d ∣ e+1} = (e+1).divisors := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun q => ⟨q.2, by omega⟩, fun q =>
      ⟨by have := Nat.le_of_dvd (Nat.succ_pos e) q.1; omega, q.1⟩⟩
  rw [eq, vonMangoldt_sum]

def mass (n : ℕ) : ℝ := ∑ d ∈ range (n+1), Λ d * mask n d

theorem mass_identity (n : ℕ) :
    mass n = Real.log (n.factorial : ℝ) - 2 * Real.log ((n/2).factorial : ℝ) := by
  rw [mass, ← log_fac_div (m := n) (le_refl n), ← log_fac_div (Nat.div_le_self n 2),
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have eq : n / d / 2 = n / 2 / d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [mask, bit, eq]
  ring

#print axioms bit_eq
#print axioms mask_bounds
#print axioms mask_last
#print axioms mass_identity
end ParityPrime
