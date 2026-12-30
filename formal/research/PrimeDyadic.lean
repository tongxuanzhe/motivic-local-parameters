import PrimeCancellation

/-! A one-sided excess on the half-line controls absolute error on the last
dyadic interval. The more general version also handles a positive sum of sectors. -/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory
namespace ParityPrime

lemma gap_int {k : ℝ → ℝ} (hk : Integrable k) (n : ℕ) (T : ℝ) :
    IntegrableOn (gap k n) (Iic T) :=
  ((integrableOn_exp_Iic T).const_mul (main k)).sub (sum_integrable hk n).integrableOn

lemma gap_mask_int {k : ℝ → ℝ} (hk : Integrable k) (n : ℕ) (T : ℝ) :
    Integrable (fun t => win T t * gap k n t) := by
  simp only [gap, mul_sub]
  exact (main_weighted T k).sub (measure_mask (sum_integrable hk n) T)

lemma pointwise {T t P Q H : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (h : P ≤ H + 2*Q) :
    (Ioc (T - log 2) T).indicator (fun _ => P) t ≤
     win T t * H + 2 * (Iic T).indicator (fun _ => Q) t := by
  rcases le_or_gt t T with ht|ht
  · rw [indicator_of_mem (mem_Iic.mpr ht)]
    by_cases h' : t ∈ Ioc (T-log 2) T
    · rw [indicator_of_mem h', win_one h', one_mul]
      exact h
    · rw [indicator_of_notMem h']
      obtain ⟨lo,hi⟩ := win_bounds T t
      linarith [mul_nonneg lo (hp.trans h), mul_nonneg (sub_nonneg.mpr hi) hq]
  · rw [indicator_of_notMem (show t ∉ Ioc (T-log 2) T from fun x => ht.not_ge x.2),
        indicator_of_notMem (mt mem_Iic.mp ht.not_ge), (win_top ht).1]
    simp

theorem sector_bound {k P Q : ℝ → ℝ} {n : ℕ} {T : ℝ}
    (hk : Integrable k) (hm : Integrable (fun u => exp u * k u))
    (hh : Integrable (fun u => exp (u/2) * |k u|)) (hc : covers k n T)
    (hp : ∀ t, 0 ≤ P t) (hq : ∀ t, 0 ≤ Q t)
    (iP : IntegrableOn P (Ioc (T-log 2) T)) (iQ : IntegrableOn Q (Iic T))
    (h : ∀ t ≤ T, P t ≤ gap k n t + 2 * Q t) :
    (∫ t in Ioc (T-log 2) T, P t) ≤
       11 * exp (T/2) * half k + 2 * ∫ t in Iic T, Q t := by
  have ip := (integrable_indicator_iff measurableSet_Ioc).2 iP
  have iq := ((integrable_indicator_iff measurableSet_Iic).2 iQ).const_mul (2:ℝ)
  have e : ∀ t, (Ioc (T-log 2) T).indicator P t ≤
           win T t * gap k n t + 2 * (Iic T).indicator Q t := by
    intro t
    by_cases ht : t ≤ T
    swap
    · rw [indicator_of_notMem (fun x => ht x.2), indicator_of_notMem (mt mem_Iic.mp ht),
          (win_top (lt_of_not_ge ht)).1]
      simp
    have aux := pointwise (T := T) (t := t) (hp t) (hq t) (h t ht)
    by_cases hl : t ∈ Ioc (T-log 2) T <;> by_cases hr : t ∈ Iic T <;>
      simpa only [Set.indicator, hl, hr, ite_true, ite_false] using aux
  have hi := integral_mono ip ((gap_mask_int hk n T).add iq) e
  rw [integral_indicator measurableSet_Ioc] at hi
  refine hi.trans ?_
  change (∫ t, win T t * gap k n t + 2 * (Iic T).indicator Q t) ≤ _
  rw [integral_add (gap_mask_int hk n T) iq, integral_const_mul, integral_indicator measurableSet_Iic]
  exact add_le_add_left ((le_abs_self _).trans (win_gap_bound hk hm hh hc)) _

theorem dyadic_absolute {k : ℝ → ℝ} {n : ℕ} {T : ℝ} (hk : Integrable k)
    (hm : Integrable (fun u => exp u * k u))
    (hh : Integrable (fun u => exp (u/2) * |k u|)) (hc : covers k n T) :
    (∫ t in Ioc (T-log 2) T, |gap k n t|) ≤
       11 * exp (T/2) * half k +
         2 * ∫ t in Iic T, max (windowSum k n t - main k * exp t) 0 := by
  apply sector_bound hk hm hh hc (fun _ => abs_nonneg _) (fun _ => le_max_right _ _)
  · exact ((gap_int hk n T).mono_set Ioc_subset_Iic_self).abs
  · simpa only [IntegrableOn, gap, neg_sub] using (gap_int hk n T).neg_part
  · intro t _
    rw [abs_le]
    unfold gap
    constructor <;> linarith [le_max_left (windowSum k n t - main k * exp t) 0,
        le_max_right (windowSum k n t - main k * exp t) 0]

#print axioms sector_bound
#print axioms dyadic_absolute
end ParityPrime
