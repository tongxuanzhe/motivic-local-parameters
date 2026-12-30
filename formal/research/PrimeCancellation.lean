import PrimeTranslate

/-! The signed parity average, including its constant and the truncation condition. -/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory
namespace ParityPrime

def main (k : ℝ → ℝ) : ℝ := ∫ u, exp u * k u
def half (k : ℝ → ℝ) : ℝ := ∫ u, exp (u/2) * |k u|
def gap (k : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  main k * exp t - windowSum k n t

lemma int_scaled {k : ℝ → ℝ} (hk : Integrable (fun u => exp u * k u)) (T : ℝ) :
    Integrable (fun u => exp (T+u) * log 2 * k u) := by
  have e : (fun u => exp (T+u) * log 2 * k u) =
    (fun u => (exp T * log 2) * (exp u * k u)) := by
      funext u; rw [exp_add]; ring
  rw [e]
  exact hk.const_mul _

lemma win_main (T : ℝ) (k : ℝ → ℝ) :
    (∫ t, win T t * (main k * exp t)) = ∫ u, exp (T+u) * log 2 * k u := by
  have e : (fun u => exp (T+u) * log 2 * k u) =
    (fun u => (exp T * log 2) * (exp u * k u)) := by
      funext u; rw [exp_add]; ring
  have e' : (fun t => win T t * (main k * exp t)) =
    (fun t => main k * (win T t * exp t)) := by funext t; ring
  rw [e, e', integral_const_mul, integral_const_mul, win_exp, main, mul_comm]

lemma main_weighted (T : ℝ) (k : ℝ → ℝ) :
    Integrable (fun t => win T t * (main k * exp t)) := by
  simp_rw [mul_left_comm (win T _) (main k)]
  exact (win_exp_integrable T).const_mul _

theorem win_gap {k : ℝ → ℝ} {n : ℕ} {T : ℝ} (hk : Integrable k)
    (hm : Integrable (fun u => exp u * k u)) (hc : covers k n T) :
    (∫ t, win T t * gap k n t) =
       ∫ u, exp (T+u) * log 2 * k u - primeMass ⌊exp (T+u)⌋₊ * k u := by
  simp only [gap, mul_sub]
  rw [integral_sub (main_weighted T k) (measure_mask (sum_integrable hk n) T),
    win_main, win_sum hc hk, integral_sub (int_scaled hm T) (shifted_integrable hc hk)]

theorem root_exp (T u : ℝ) : √(exp (T+u)) = exp (T/2) * exp (u/2) := by
  rw [← exp_add, show T+u = (T/2+u/2)+(T/2+u/2) by ring, exp_add,
      Real.sqrt_mul_self (exp_pos _).le]

theorem win_gap_bound {k : ℝ → ℝ} {n : ℕ} {T : ℝ} (hk : Integrable k)
    (hm : Integrable (fun u => exp u * k u))
    (hh : Integrable (fun u => exp (u/2) * |k u|)) (hc : covers k n T) :
    |∫ t, win T t * gap k n t| ≤ 11 * exp (T/2) * half k := by
  rw [win_gap hk hm hc, half, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((int_scaled hm T).sub (shifted_integrable hc hk)).abs
      (hh.const_mul (11 * exp (T/2)))
  intro u
  change |exp (T+u) * log 2 * k u - primeMass ⌊exp (T+u)⌋₊ * k u| ≤ _
  rw [← sub_mul, abs_mul, abs_sub_comm]
  have h := mul_le_mul_of_nonneg_right (prime_sqrt (exp_pos (T+u)).le) (abs_nonneg (k u))
  rw [root_exp] at h
  exact h.trans_eq (by ring)

#print axioms win_main
#print axioms win_gap
#print axioms win_gap_bound
end ParityPrime
