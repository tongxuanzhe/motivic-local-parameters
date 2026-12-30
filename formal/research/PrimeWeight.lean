import PrimeMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral

/-! The positive cutoff on the logarithmic line. -/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory
namespace ParityPrime

def win (T t : ℝ) : ℝ := bit ⌊exp (T-t)⌋₊
def stair (T t : ℝ) : ℝ := (⌊exp (T-t)⌋₊:ℝ) * exp t

theorem win_measurable (T : ℝ) : Measurable (win T) := by
  unfold win
  exact (measurable_of_countable bit).comp (by fun_prop)

theorem win_bounds (T t : ℝ) : 0 ≤ win T t ∧ win T t ≤ 1 := by
  rw [win, bit_eq]
  constructor
  · positivity
  · exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))

theorem win_top {T t : ℝ} (ht : T < t) : win T t = 0 ∧ stair T t = 0 := by
  have h : ⌊exp (T-t)⌋₊ = 0 := Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr (by linarith))
  simp [win, stair, h, bit]

theorem win_one {T t : ℝ} (ht : t ∈ Ioc (T-log 2) T) : win T t = 1 := by
  rcases ht with ⟨a,b⟩
  have h₁ : 1 ≤ exp (T-t) := one_le_exp_iff.mpr (by linarith)
  have h₂ : exp (T-t) < 2 := by
    apply (lt_log_iff_exp_lt (by norm_num)).mp
    linarith
  have k₁ : 1 ≤ ⌊exp (T-t)⌋₊ := (Nat.le_floor (by simpa using h₁))
  have k₂ : ⌊exp (T-t)⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr (by simpa using h₂)
  simp [win, show ⌊exp (T-t)⌋₊=1 by omega, bit_eq]

theorem win_mask {p : ℕ} (hp : 0 < p) (T u : ℝ) :
    win T (log (p:ℝ) - u) = mask ⌊exp (T+u)⌋₊ p := by
  rw [win, mask, show T - (log (p:ℝ) - u) = T+u-log p by ring,
      exp_sub, exp_log (by positivity), Nat.floor_div_natCast]

theorem win_diff (T t : ℝ) :
    win T t * exp t = stair T t - stair T (t+log 2) := by
  rw [win, bit, stair, stair, show T-(t+log 2)=T-t-log 2 by ring,
    exp_sub (T-t), exp_log (by norm_num), exp_add, exp_log (by norm_num)]
  have h := Nat.floor_div_natCast (exp (T-t)) 2
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  ring

theorem stair_bounds (T t : ℝ) :
    stair T t ≤ exp T ∧ exp T - stair T t ≤ exp t := by
  have h : exp (T-t) * exp t = exp T := by rw [← exp_add, sub_add_cancel]
  unfold stair
  have lo := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos (T-t)).le) (exp_pos t).le
  have hi := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (exp (T-t))).le (exp_pos t).le
  constructor <;> linarith
#print axioms win_mask
#print axioms win_one
#print axioms win_diff
end ParityPrime
