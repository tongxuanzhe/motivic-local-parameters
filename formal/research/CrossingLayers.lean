import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local reduction at variable depth. No endpoint rigidity is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CrossingLayers

def layer (a c e t : ℝ) : ℝ := min c (max (a - t / e) 0)

lemma layer_bounds {a c e t : ℝ} (hc : 0 ≤ c) :
    0 ≤ layer a c e t ∧ layer a c e t ≤ c ∧
    (0 < layer a c e t → layer a c e t + t / e ≤ a) := by
  refine ⟨le_min hc (le_max_right _ _), min_le_left _ _, ?_⟩
  intro h
  have hl : layer a c e t ≤ max (a - t / e) 0 := min_le_right _ _
  rw [max_eq_left (by by_contra! hn; rw [max_eq_right hn.le] at hl; linarith)] at hl
  linarith

lemma ramp_integral {a e b : ℝ} (he : 0 < e) (hb : 0 ≤ b) (hab : e * a ≤ b) :
    (∫ t in (0 : ℝ)..b, max (a - t / e) 0) = e * (max a 0)^2 / 2 := by
  have hz : ∀ l : ℝ, l ≤ b → e * a ≤ l →
      (∫ t in l..b, max (a - t / e) 0) = 0 := by
    intro l hl h
    calc
      _ = ∫ _ in l..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hl]
        intro t ht
        exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ he).mpr
          ((mul_comm a e).le.trans (h.trans ht.1))))
      _ = 0 := by simp
  rcases le_total a 0 with ha | ha
  · rw [hz 0 hb (mul_nonpos_of_nonneg_of_nonpos he.le ha), max_eq_right ha]
    ring
  have hh := mul_nonneg he.le ha
  have hcont : Continuous (fun t : ℝ => max (a - t / e) 0) :=
    (continuous_const.sub (continuous_id'.div_const _)).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (e * a)) (hcont.intervalIntegrable _ b),
      hz (e * a) hab le_rfl, add_zero, max_eq_left ha]
  calc
    _ = ∫ t in (0 : ℝ)..(e * a), (a - t / e) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hh]
      intro t ht
      exact max_eq_left (sub_nonneg.mpr ((div_le_iff₀ he).mpr (ht.2.trans (mul_comm e a).le)))
    _ = _ := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
        ((continuous_id'.div_const e).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
      field_simp
      ring

theorem layer_integral {a c e b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : 0 < e) (hab : e * a ≤ b) :
    (∫ t in Ioc (0 : ℝ) b, layer a c e t) =
      e * (a * c - c^2 / 2 + (max (c-a) 0)^2 / 2) := by
  have hb := (mul_nonneg he.le ha).trans hab
  have hd : (fun t => layer a c e t) = fun t => max (a - t / e) 0 -
      max (a-c - t / e) 0 := by
    funext t
    unfold layer
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have hr : ∀ z : ℝ, Continuous (fun t : ℝ => max (z - t / e) 0) :=
    fun _ => (continuous_const.sub (continuous_id'.div_const _)).max continuous_const
  rw [hd, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_sub ((hr a).intervalIntegrable _ _)
      ((hr (a-c)).intervalIntegrable _ _),
    ramp_integral he hb hab, ramp_integral he hb
      ((mul_le_mul_of_nonneg_left (sub_le_self a hc) he.le).trans hab), max_eq_left ha]
  rcases le_total c a with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Only monotonicity of the fixed rank s is used. -/
lemma below_at_interior {s S : ℝ → ℝ} {r R t : ℝ} (hs : Monotone s)
    (ht : 0 ≤ t) (htr : t < r)
    (hi : IntegrableOn (fun u => S u - R) (Ioc 0 r))
    (hn : ∀ u ∈ Ioc 0 r, R ≤ S u) (hdom : ∀ u ∈ Ioc 0 r, s u ≤ S u)
    (hz : ∫ u in Ioc (0 : ℝ) r, S u - R = 0) : s t ≤ R := by
  have hsub : Ioc t r ⊆ Ioc 0 r := Ioc_subset_Ioc_left ht
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] (fun u => S u - R) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using sub_nonneg.mpr (hn u hu)
  have hh : (r - t) * (s t - R) ≤ 0 := calc
    _ = ∫ _ in Ioc t r, s t - R := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le htr.le, smul_eq_mul]
    _ ≤ ∫ u in Ioc t r, S u - R := by
      refine setIntegral_mono_on (integrableOn_const ?_) (hi.mono_set hsub) measurableSet_Ioc ?_
      · exact measure_Ioc_lt_top.ne
      · intro u hu
        exact sub_le_sub ((hs hu.1.le).trans (hdom u (hsub hu))) (le_refl R)
    _ ≤ ∫ u in Ioc (0 : ℝ) r, S u - R :=
      setIntegral_mono_set hi hnon (Eventually.of_forall hsub)
    _ = _ := hz
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (sub_pos.mpr htr))

theorem below_ae {s R : ℝ → ℝ} {S : ℝ → ℝ → ℝ} {b : ℝ}
    (hs : Monotone s)
    (hi : ∀ r > 0, IntegrableOn (fun u => S r u - R r) (Ioc 0 r))
    (hn : ∀ r > 0, ∀ u ∈ Ioc 0 r, R r ≤ S r u)
    (hdom : ∀ r > 0, ∀ u ∈ Ioc 0 r, s u ≤ S r u)
    (hz : ∀ r > 0, ∫ u in Ioc (0 : ℝ) r, S r u - R r = 0) :
    s ≤ᵐ[volume.restrict (Ioc 0 b)] R := by
  have hc : ∀ᵐ t : ℝ, ContinuousAt s t :=
    ae_iff.mpr (hs.countable_not_continuousAt.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hc] with t ht hct
  refine le_of_tendsto (hct.continuousWithinAt (s := Iio t)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
  exact below_at_interior hs hu.1.le hu.2 (hi t ht.1) (hn t ht.1) (hdom t ht.1) (hz t ht.1)

/-- Integrate only the tail of the fixed rank. Auxiliary ranks may vary with depth. -/
theorem local_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {A C E : Ω → ℝ} {w b : ℝ} {s R : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hw : 0 ≤ w) (ha : ∀ x, 0 ≤ A x) (hc : ∀ x, 0 ≤ C x)
    (he : ∀ x, 0 < E x) (hb : ∀ x, E x * A x ≤ b)
    (hs : Monotone s)
    (hi : ∀ r > 0, IntegrableOn (fun u => S r u - R r) (Ioc 0 r))
    (hn : ∀ r > 0, ∀ u ∈ Ioc 0 r, R r ≤ S r u)
    (hdom : ∀ r > 0, ∀ u ∈ Ioc 0 r, s u ≤ S r u)
    (hz : ∀ r > 0, ∫ u in Ioc (0 : ℝ) r, S r u - R r = 0)
    (hm : ∀ r > 0, (∫ x, layer (A x) (C x) (E x) r ∂μ) = w * (1 - R r))
    (hint : Integrable (Function.uncurry fun x t => layer (A x) (C x) (E x) t)
      (μ.prod (volume.restrict (Ioc 0 b))))
    (hquad : Integrable (fun x => E x * (A x * C x - C x^2 / 2)) μ) :
    (∫ x, E x * (A x * C x - C x^2 / 2) ∂μ) ≤ w * ∫ t in Ioc (0 : ℝ) b, 1 - s t := by
  have htail : Antitone (fun t => 1 - s t) := fun _ _ h => sub_le_sub_left (hs h) _
  calc
    _ ≤ ∫ x, ∫ t in Ioc (0 : ℝ) b, layer (A x) (C x) (E x) t ∂volume ∂μ := by
      refine integral_mono hquad hint.integral_prod_left ?_
      intro x
      change _ ≤ ∫ t in Ioc (0 : ℝ) b, layer (A x) (C x) (E x) t
      rw [layer_integral (ha x) (hc x) (he x) (hb x)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (he x).le
    _ = ∫ t in Ioc (0 : ℝ) b, ∫ x, layer (A x) (C x) (E x) t ∂μ :=
      integral_integral_swap hint
    _ ≤ ∫ t in Ioc (0 : ℝ) b, w * (1 - s t) := by
      refine integral_mono_ae hint.integral_prod_right (htail.intervalIntegrable.1.const_mul w) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, below_ae hs hi hn hdom hz] with t ht hst
      change (∫ x, layer (A x) (C x) (E x) t ∂μ) ≤ _
      rw [hm t ht.1]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) hw
    _ = _ := integral_const_mul _ _


lemma scale_integral {f : ℝ → ℝ} {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    q * (∫ u in Ioc (0 : ℝ) r, f (u*q)) = ∫ t in Ioc (0 : ℝ) (r*q), f t := by
  rw [← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_of_le (mul_nonneg hr hq), ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right, zero_mul]

lemma reduction_excess {S : ℝ → ℝ} {r q x R : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    (hs : Monotone S)
    (hred : 2 * (∫ t in (0 : ℝ)..1, S (t * (r*q))) - x - R = R - x) :
    (∫ t in Ioc (0 : ℝ) r, S (t*q) - R) = 0 := by
  have hmean : (∫ t in (0 : ℝ)..1, S (t * (r*q))) = R := by linarith
  have hsc : r * (∫ t in (0 : ℝ)..1, S (t * (r*q))) =
      ∫ t in Ioc (0 : ℝ) r, S (t*q) := by
    simp_rw [← mul_assoc]
    rw [intervalIntegral.integral_of_le zero_le_one,
      scale_integral (f := fun t => S (t*q)) zero_le_one hr.le, one_mul]
  have hi : Integrable (fun t => S (t*q)) (volume.restrict (Ioc 0 r)) :=
    (hs.comp (monotone_id.mul_const hq)).intervalIntegrable.1
  rw [integral_sub hi (integrable_const R), ← hsc, hmean,
        setIntegral_const, Real.volume_real_Ioc_of_le hr.le, smul_eq_mul]
  ring

lemma layer_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {A C E : Ω → ℝ} {b : ℝ} (ma : Measurable A) (mc : Measurable C) (me : Measurable E)
    (hc : ∀ x, 0 ≤ C x) (ic : Integrable C μ) :
    Integrable (Function.uncurry fun x t => layer (A x) (C x) (E x) t)
      (μ.prod (volume.restrict (Ioc 0 b))) := by
  refine (ic.comp_fst _).mono' ?_ (Eventually.of_forall ?_)
  · have hm : Measurable (Function.uncurry fun x t => layer (A x) (C x) (E x) t) :=
      (mc.comp measurable_fst).min (((ma.comp measurable_fst).sub
        (measurable_snd.div (me.comp measurable_fst))).max measurable_const)
    exact hm.aestronglyMeasurable
  · rintro ⟨x,t⟩
    change ‖layer (A x) (C x) (E x) t‖ ≤ C x
    obtain ⟨a,c,-⟩ := layer_bounds (a := A x) (e := E x) (t := t) (hc x)
    rwa [Real.norm_eq_abs, abs_of_nonneg a]

/-- The distance equality is on [0,1]. The final expression is at depth b*q.
    In the prime application q = log p times the local density. -/
theorem from_reduction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {A C E : Ω → ℝ} {w b q x₀ : ℝ} {s R : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hw : 0 < w) (hq : 0 ≤ q) (hb₀ : 0 ≤ b)
    (ha : ∀ x, 0 ≤ A x) (hc : ∀ x, 0 ≤ C x)
    (he : ∀ x, 0 < E x) (hb : ∀ x, E x * A x ≤ b)
    (ma : Measurable A) (mc : Measurable C) (me : Measurable E)
    (ic : Integrable C μ) (ic₂ : Integrable (fun x => E x * C x^2) μ)
    (hs : Monotone s) (hs' : ∀ r > 0, Monotone (S r))
    (hn : ∀ r > 0, ∀ u ≥ 0, R r ≤ S r u) (hd : ∀ r > 0, ∀ u ≥ 0, s u ≤ S r u)
    (hred : ∀ r > 0, 2 * (∫ t in (0 : ℝ)..1, S r (t * (r*q))) - x₀ - R r = R r - x₀)
    (hm : ∀ r > 0, R r = 1 - (∫ x, layer (A x) (C x) (E x) r ∂μ) / w) :
    q * ((∫ x, E x * A x * C x ∂μ) - (∫ x, E x * C x^2 ∂μ) / 2) ≤
      w * (b*q - ∫ u in Ioc (0 : ℝ) (b*q), s u) := by
  have iac : Integrable (fun x => E x * A x * C x) μ := by
    refine (ic.const_mul b).mono' ((me.mul ma).mul mc).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (he x).le (ha x)) (hc x))]
    exact mul_le_mul_of_nonneg_right (hb x) (hc x)
  have hquad : Integrable (fun x => E x * (A x * C x - C x^2 / 2)) μ := by
    simp only [mul_sub, ← mul_assoc, ← mul_div_assoc]
    exact iac.sub (ic₂.div_const 2)
  have hloc := local_bound (S := fun r t => S r (t*q)) (R := R) hw.le ha hc he hb
    (show Monotone (fun t => s (t*q)) from hs.comp (monotone_id.mul_const hq))
    (fun r hr => (((hs' r hr).comp (monotone_id.mul_const hq)).intervalIntegrable.1).sub
      (integrableOn_const measure_Ioc_lt_top.ne))
    (fun r hr t ht => hn r hr _ (mul_nonneg ht.1.le hq))
    (fun r hr t ht => hd r hr _ (mul_nonneg ht.1.le hq))
    (fun r hr => reduction_excess hr hq (hs' r hr) (hred r hr))
    (fun r hr => by rw [hm r hr, sub_sub_cancel, mul_div_cancel₀ _ hw.ne'])
    (layer_integrable ma mc me hc ic) hquad
  simp only [mul_sub, ← mul_assoc, ← mul_div_assoc] at hloc
  rw [integral_sub iac (ic₂.div_const 2), integral_div] at hloc
  have htail := scale_integral (f := fun t => 1 - s t) hb₀ hq
  rw [integral_sub (integrable_const (1 : ℝ)) hs.intervalIntegrable.1,
    setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg hb₀ hq),
    smul_eq_mul, mul_one, sub_zero] at htail
  refine (mul_le_mul_of_nonneg_left hloc hq).trans_eq ?_
  rw [mul_left_comm, htail]

end CrossingLayers
