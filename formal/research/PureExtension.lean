import PureHom
import Mathlib.Algebra.Module.Prod

/-! A simultaneous change of basis for the extension and all Weil operators. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace PureWD

variable {K U W I : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def shear (t : W →ₗ[K] U) : (U × W) ≃ₗ[K] (U × W) where
  toFun x := (x.1 + t x.2, x.2)
  invFun x := (x.1 - t x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

def block (f : Module.End K U) (g : Module.End K W) (b : W →ₗ[K] U) (x : U × W) :
    U × W := (f x.1 + b x.2, g x.2)

theorem shear_block {t b : W →ₗ[K] U} {f : Module.End K U} {g : Module.End K W}
    (h : gap f g t = b) (x : U × W) :
    shear t (block f g b x) = block f g 0 (shear t x) := by
  have e := LinearMap.congr_fun h x.2
  rw [gap_apply] at e
  change (f x.1 + b x.2 + t (g x.2), g x.2) = (f (x.1 + t x.2) + 0, g x.2)
  rw [← e, add_assoc, sub_add_cancel, map_add, add_zero]

theorem shear_commute {t : W →ₗ[K] U} {l : U ≃ₗ[K] U} {r : W ≃ₗ[K] W}
    (h : conj l r t = t) (x : U × W) :
    shear t (l x.1, r x.2) = (l (shear t x).1, r (shear t x).2) := by
  have e := LinearMap.congr_fun h (r x.2)
  rw [conj_apply, r.symm_apply_apply] at e
  change (l x.1 + t (r x.2), r x.2) = (l (x.1 + t x.2), r x.2)
  rw [map_add, e]

structure Covariant (T : Triple K U) (l : I → U ≃ₗ[K] U) (c : I → K) : Prop where
  nil : IsNilpotent T.F
  down : ∀ i v, l i (T.F v) = c i • T.F (l i v)
  up : ∀ i v, l i (T.E v) = (c i)⁻¹ • T.E (l i v)

/-- k = 1 for equal weights. The result also holds at k = 0. -/
theorem split [CharZero K] (A : Triple K U) (B : Triple K W)
    (l : I → U ≃ₗ[K] U) (r : I → W ≃ₗ[K] W) (c : I → K)
    (hc : ∀ i, c i ≠ 0) (hl : Covariant A l c) (hr : Covariant B r c)
    (b : W →ₗ[K] U) (h : ∀ i v, l i (b v) = c i • b (r i v))
    (k : ℕ) (hk : gap A.H B.H b = -((k:K)+1) • b) :
    ∃ T : ((U × W) ≃ₗ[K] (U × W)),
      (∀ u, T (u, 0) = (u, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
      (∀ i (x : U × W), T (l i x.1, r i x.2) = (l i (T x).1, r i (T x).2)) ∧
      ∀ x, T (block A.F B.F b x) = block A.F B.F 0 (T x) := by
  obtain ⟨n, hn⟩ := nil_gap hl.nil hr.nil
  have hb (i) : conj (l i) (r i) b = c i • b := by
    ext x
    rw [conj_apply, h, (r i).apply_symm_apply, LinearMap.smul_apply]
  obtain ⟨t, ht, fixed⟩ := (onHom A B).simultaneous (R := fun i => conj (l i) (r i))
    hc (fun i => scale_gap (hl.down i) (hr.down i))
    (fun i => scale_gap (hl.up i) (hr.up i)) hb hk (n := n)
    (by change (gap A.F B.F ^ n) b = 0; rw [hn, LinearMap.zero_apply])
  refine ⟨shear t, ?_, fun x => rfl, fun i => shear_commute (fixed i), shear_block ht⟩
  intro u
  change (u + t 0, (0:W)) = _
  rw [map_zero, add_zero]

#print axioms shear_block
#print axioms shear_commute
#print axioms split
end PureWD
