import TwinSign

/-!
Scaling all divisors by a common number preserves the cost. This permits
large internal coefficients for a product of effective and dominated
divisors, without enlarging the count or the external coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise Topology
noncomputable section
namespace TwinZeros
variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]

namespace Geometry
variable (G : Geometry D A)
def flex (r : ℕ) (H : D) (R γ : ℝ) : Set A :=
  {x | ∃ (c : ℝ) (v : D), ∃ y ∈ G.gen H ^ r, |c| ≤ R^r ∧ G.eff v ∧ G.dom H v ∧
    c^2 * G.deg H v ≤ γ ∧ c • (G.cl v * y) = x}

def massLaw (n : ℕ) : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ H v : D, G.deg (R • H) v = R^(2*n+1) * G.deg H v

variable {G} {H : D} {R γ : ℝ} {n : ℕ}

theorem scaleProd (hr : 0 ≤ R) {x : A} (hx : x ∈ G.gen H ^ n) :
    (R^n) • x ∈ G.gen (R • H) ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at hx
    simp [hx]
  | succ m ih =>
    rw [pow_succ'] at hx ⊢
    obtain ⟨v,⟨u,hu,rfl⟩,y,hy,rfl⟩ := hx
    rw [pow_succ', mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact Set.mul_mem_mul ⟨R • u, dom_scale hu hr, map_smul G.cl _ _⟩ (ih hy)

theorem normalize (law : G.massLaw n) (hr : 0 < R) {x : A}
    (hx : x ∈ G.flex (n+1) H R γ) : R • x ∈ G.term (n+1) (R • H) γ := by
  obtain ⟨c,v,y,hy,hc,hv,hd,cost,rfl⟩ := hx
  refine ⟨c / R^(n+1), R • v, R^(n+1) • y, scaleProd hr.le hy,
    ?_, G.scale_eff hr.le hv, dom_scale hd hr.le, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (pow_pos hr _)]
    exact (div_le_one (by positivity)).mpr hc
  · rw [map_smul, smul_eq_mul, law hr, show 2*n+1 = n+n+1 by omega, pow_succ R (n+n), pow_add R n n]
    convert cost using 1
    rw [pow_succ R n]
    field_simp
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp

theorem larger (c : G.cvx H) (h : 1 ≤ R) : G.cvx (R • H - H) := by
  simpa only [sub_smul, one_smul] using G.scale (sub_nonneg.mpr h) c
end Geometry

variable [Algebra ℂ A] {G : Geometry D A} {E : Errors A}
  {X : A} {n k : ℕ} {H : ℕ → D} {R γ : ℕ → ℝ}

theorem Within.normalize (h : Within E k (fun i => G.flex (n+1) (H i) (R i) (γ i))
      (fun i => G.cl (H i) * X)) (law : G.massLaw n) (hr : ∀ i, 0 < R i)
    (hs : ∀ y, E.small y → E.small (fun i => R i • y i)) :
    Within E k (fun i => G.term (n+1) (R i • H i) (γ i))
      (fun i => G.cl (R i • H i) * X) := by
  let L (i : ℕ) : A →ₗ[ℂ] A :=
    { toFun := fun x => R i • x
      map_add' := fun x y => by simp only [Algebra.smul_def, mul_add]
      map_smul' := fun c x => by simp only [RingHom.id_apply, Algebra.smul_def]; ring }
  have q := h.map (T := fun i => G.term (n+1) (R i • H i) (γ i)) L
    (fun _ hz => hs _ hz) (fun i _ hx => Geometry.normalize law (hr i) hx)
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_mul_assoc] using q

#print axioms Geometry.scaleProd
#print axioms Geometry.normalize
#print axioms Within.normalize
end TwinZeros
