import PrimeWeight

/-! Integrate the parity cutoff by subtracting the limiting constant before translation. -/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory
namespace ParityPrime

def residual (T t : ℝ) : ℝ :=
  (Iic T).indicator (fun _ => exp T) t - stair T t

theorem residual_integrable (T : ℝ) : Integrable (residual T) := by
  have h : Integrable ((Iic T).indicator exp) :=
      (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_exp_Iic T)
  have meas : Measurable (residual T) := by
    unfold residual stair
    exact (measurable_const.indicator measurableSet_Iic).sub (by fun_prop)
  refine h.mono' meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  unfold residual
  rw [Real.norm_eq_abs]
  rcases le_or_gt t T with e|e
  · rw [indicator_of_mem (mem_Iic.mpr e), indicator_of_mem (mem_Iic.mpr e),
      abs_of_nonneg (sub_nonneg.mpr (stair_bounds T t).1)]
    exact (stair_bounds T t).2
  · rw [indicator_of_notMem (mt mem_Iic.mp e.not_ge), indicator_of_notMem (mt mem_Iic.mp e.not_ge),
      (win_top e).2]
    simp

lemma step_difference (T t : ℝ) :
    (Iic T).indicator (fun _ => exp T) t -
        (Iic T).indicator (fun _ => exp T) (t+log 2) =
      (Ioc (T-log 2) T).indicator (fun _ => exp T) t := by
  have h := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  simp only [Set.indicator, mem_Iic, mem_Ioc]
  split_ifs <;> grind

theorem win_residual (T : ℝ) :
    (fun t => win T t * exp t) =
      fun t => (Ioc (T-log 2) T).indicator (fun _ => exp T) t +
        (residual T (t+log 2) - residual T t) := by
  funext t
  rw [win_diff, ← step_difference]
  unfold residual
  ring

lemma step_integrable (T : ℝ) :
    Integrable ((Ioc (T-log 2) T).indicator (fun _ => exp T)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

theorem win_exp_integrable (T : ℝ) : Integrable (fun t => win T t * exp t) := by
  rw [win_residual]
  have h := residual_integrable T
  exact (step_integrable T).add ((h.comp_add_right (log 2)).sub h)

theorem win_exp (T : ℝ) :
    (∫ t : ℝ, win T t * exp t) = exp T * log 2 := by
  have h := residual_integrable T
  have ha := h.comp_add_right (log 2)
  have hd : Integrable (fun t => residual T (t+log 2) - residual T t) := ha.sub h
  rw [win_residual, integral_add (step_integrable T) hd, integral_sub ha h,
      integral_add_right_eq_self, sub_self, add_zero,
      integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le
      (by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)] : T-log 2 ≤ T)]
  rw [smul_eq_mul]
  ring

#print axioms residual_integrable
#print axioms win_exp_integrable
#print axioms win_exp
end ParityPrime
