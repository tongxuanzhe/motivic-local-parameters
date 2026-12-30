import TwinShell
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
A real vector space of divisors with a convex cone and a cone of effective
divisors. The target is the class ring, viewed as a real algebra. The
calculation applies to one ordinary class and uses no reflection error.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter
open scoped Pointwise
noncomputable section
namespace TwinZeros
variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]

structure Geometry (D A : Type*) [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A] where
  cvx : D → Prop
  eff : D → Prop
  add {a b : D} : cvx a → cvx b → cvx (a+b)
  scale {u : ℝ} {a : D} : 0 ≤ u → cvx a → cvx (u • a)
  scale_eff {u : ℝ} {a : D} : 0 ≤ u → eff a → eff (u • a)
  cl : D →ₗ[ℝ] A
  deg : D → D →ₗ[ℝ] ℝ

namespace Geometry
variable (G : Geometry D A)

def dom (H u : D) := G.cvx (H+u) ∧ G.cvx (H-u)
def gen (H : D) : Set A := {a | ∃ u, G.dom H u ∧ G.cl u = a}
def ordinary (r : ℕ) (z base next : D) : Set A :=
  {a | ∃ x ∈ G.gen next, ∃ y ∈ G.gen base ^ r, G.cl z * (x * y) = a}

def term (n : ℕ) (H : D) (γ : ℝ) : Set A :=
  {a | ∃ (c : ℝ) (v : D), ∃ y ∈ G.gen H ^ n, |c| ≤ 1 ∧ G.eff v ∧ G.dom H v ∧
    c^2 * G.deg H v ≤ γ ∧ c • (G.cl v * y) = a}

variable {G} {u H B z V : D} {e d : ℝ} {n : ℕ}

lemma dom_extend (hu : G.dom B u) (h : G.cvx (H-B)) : G.dom H u := by
  constructor
  · convert G.add h hu.1 using 1
    abel
  · convert G.add h hu.2 using 1
    abel

lemma dom_self (h : G.cvx B) : G.dom B B := by
  refine ⟨G.add h h, ?_⟩
  simpa using G.scale (le_refl (0:ℝ)) h

lemma dom_scale (hu : G.dom B u) (he : 0 ≤ e) : G.dom (e • B) (e • u) := by
  constructor
  · simpa only [smul_add] using G.scale he hu.1
  · simpa only [smul_sub] using G.scale he hu.2

lemma enlarge (h : G.cvx (H-B)) (n : ℕ) : G.gen B ^ n ⊆ G.gen H ^ n := by
  apply Set.pow_subset_pow_left
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, dom_extend hu h, rfl⟩

/-- All transitions use the same scalar e^3 on the effective divisor. -/
theorem transfer {a : A} {b : ℝ} (he : 0 < e) (he' : e ≤ 1) (hb : 0 ≤ b)
    (hz : G.cvx z) (hz' : G.eff z)
    (cz : G.cvx (H - (e⁻¹)^5 • z)) (cb : G.cvx (H-B))
    (cv : G.cvx (H - (b * e^2) • V))
    (dz : G.deg H z ≤ d) (ha : a ∈ G.ordinary n z B V) :
    b • a ∈ G.term (n+1) H (d*e) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := ha
  refine ⟨e^3, (e⁻¹)^5 • z, G.cl ((b*e^2) • u) * y, ?_, ?_,
    G.scale_eff (by positivity) hz', dom_extend (dom_self (G.scale (by positivity) hz)) cz,
    ?_, ?_⟩
  · rw [pow_succ']
    exact Set.mul_mem_mul ⟨_, dom_extend (dom_scale hu (by positivity)) cv, rfl⟩
      (enlarge cb n hy)
  · rw [abs_of_pos (by positivity)]
    exact pow_le_one₀ he.le he'
  · rw [map_smul, smul_eq_mul]
    calc
      _ = G.deg H z * e := by field_simp
      _ ≤ d * e := mul_le_mul_of_nonneg_right dz he.le
  · rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul]
    congr 1
    field_simp

theorem last_term {a : A} (he : 0 < e) (hv : G.cvx V) (hv' : G.eff V)
    (cb : G.cvx (H-B)) (cv : G.cvx (H-e^6 • V))
    (dv : e^5 * G.deg H V ≤ d) (ha : a ∈ G.gen B ^ n) :
    (e^6) • (G.cl V * a) ∈ G.term n H (d*e) := by
  refine ⟨1, e^6 • V, a, enlarge cb n ha, by simp, G.scale_eff (by positivity) hv',
    dom_extend (dom_self (G.scale (by positivity) hv)) cv, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    convert mul_le_mul_of_nonneg_right dv he.le using 1
    ring
  · simp only [map_smul, one_smul, smul_mul_assoc]

end Geometry

def polarize (z B U V W : D) (e : ℝ) : D :=
  (e⁻¹)^5 • z + B + e^2 • U + e^4 • V + e^6 • W

structure ConvexFrame (G : Geometry D A) (z B U V W : D) : Prop where
  cz : G.cvx z
  ez : G.eff z
  cb : G.cvx B
  cu : G.cvx U
  cv : G.cvx V
  cw : G.cvx W
  ew : G.eff W

theorem gaps {G : Geometry D A} {z B U V W : D} (a : ConvexFrame G z B U V W)
    {e : ℝ} (he : 0 < e) :
    let H := polarize z B U V W e
    G.cvx H ∧ G.cvx (H - (e⁻¹)^5 • z) ∧ G.cvx (H-B) ∧ G.cvx (H-e^2 • U) ∧
      G.cvx (H-e^4 • V) ∧ G.cvx (H-e^6 • W) := by
  have z' := G.scale (show 0 ≤ (e⁻¹)^5 by positivity) a.cz
  have u' := G.scale (show 0 ≤ e^2 by positivity) a.cu
  have v' := G.scale (show 0 ≤ e^4 by positivity) a.cv
  have w' := G.scale (show 0 ≤ e^6 by positivity) a.cw
  have zb := G.add z' a.cb
  have vw := G.add v' w'
  dsimp only [polarize]
  refine ⟨G.add (G.add (G.add zb u') v') w', ?_, ?_, ?_, ?_, ?_⟩
  · convert G.add (G.add a.cb u') vw using 1
    abel
  · convert G.add (G.add z' u') vw using 1
    abel
  · convert G.add zb vw using 1
    abel
  · convert G.add (G.add zb u') w' using 1
    abel
  · convert G.add (G.add zb u') v' using 1
    abel

#print axioms Geometry.transfer
#print axioms Geometry.last_term
#print axioms gaps

end TwinZeros
