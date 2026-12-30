import PureCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! The absolute-value convention of geometric Frobenius and a sharp
obstruction at the next pair of weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PureWD

/-- For a geometric Frobenius power with norm factor c = q^(-d)
the weight of an eigenvalue z is 2 log |z| / (d log q). -/
def wlog (c z : ℂ) : ℂ := (((-2) * Real.log ‖z‖ / Real.log ‖c‖ : ℝ) : ℂ)

theorem wlog_shift {c : ℂ} (hc : c ≠ 0) (hs : ‖c‖ < 1) (z : ℂ) (hz : z ≠ 0) :
    wlog c (c*z) = wlog c z - 2 := by
  have ne := (Real.log_neg (norm_pos_iff.mpr hc) hs).ne
  have h : (-2) * Real.log ‖c*z‖ / Real.log ‖c‖ =
      (-2) * Real.log ‖z‖ / Real.log ‖c‖ - 2 := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hz)]
    field_simp
    ring
  unfold wlog
  rw [h]
  push_cast
  rfl

variable {U W I : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {F : Module.End ℂ U} {G : Module.End ℂ W} {l : I → U ≃ₗ[ℂ] U}
  {r : I → W ≃ₗ[ℂ] W} {c : I → ℂ} {p : I} {u v : ℤ}

theorem split_weil
    (hp : PureStrings F (l p) (wlog (c p)) u)
    (hq : PureStrings G (r p) (wlog (c p)) v)
    (hl : WeilData F l c p) (hr : WeilData G r c p)
    (hc : ∀ i, c i ≠ 0) (hs : ‖c p‖ < 1)
    (b : W →ₗ[ℂ] U) (h : ∀ i y, l i (b y) = c i • b (r i y)) (hw : v ≤ u + 1) :
    ∃ T : ((U × W) ≃ₗ[ℂ] (U × W)),
      (∀ x, T (x, 0) = (x, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
      (∀ i (x : U × W), T (l i x.1, r i x.2) = (l i (T x).1, r i (T x).2)) ∧
      ∀ x, T (block F G b x) = block F G 0 (T x) := by
  apply split_pure hp hq hl hr hc (wlog_shift (hc p) hs) b h (k := (u+1-v).toNat)
  have e : u+1 = v + ((u+1-v).toNat : ℤ) := by omega
  exact_mod_cast e

/-- A length-two string cannot be conjugated to two singletons. -/
theorem gap_two_obstruction :
    ¬ ∃ T : ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
      ∀ x, T (block 0 0 (LinearMap.id : ℂ →ₗ[ℂ] ℂ) x) =
        block (0 : Module.End ℂ ℂ) (0 : Module.End ℂ ℂ) 0 (T x) := by
  rintro ⟨T, h⟩
  have e : T (1,0) = T (0,0) := by
    simpa [block] using (h (0,1)).trans (h (0,0)).symm
  have := congrArg Prod.fst (T.injective e)
  exact one_ne_zero this

#print axioms wlog_shift
#print axioms split_weil
#print axioms gap_two_obstruction
end PureWD
