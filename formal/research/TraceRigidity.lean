import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-dimensional rigidity for a normalized regular trace.
    This file uses no arithmetic or spectral library. -/
noncomputable section
open Filter
open scoped Topology

namespace TraceRigidity
variable {I : Type*} [Fintype I]

theorem defect (D : ℝ) (n : I → ℕ) (a : I → ℂ) :
    (D - ∑ i, (n i : ℝ)^2) + (D - ∑ i, ‖a i‖^2) +
      (∑ i, ‖a i - (n i : ℂ)‖^2) = 2 * (D - ∑ i, (n i : ℝ) * (a i).re) := by
  have eq (i : I) : ‖a i - (n i : ℂ)‖^2 =
      ‖a i‖^2 + (n i : ℝ)^2 - 2 * ((n i : ℝ) * (a i).re) := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem bound {D ε : ℝ} {n : I → ℕ} {a : I → ℂ}
    (dim : (∑ i, (n i : ℝ)^2) ≤ D) (norm : (∑ i, ‖a i‖^2) ≤ D)
    (attain : D - ε ≤ ∑ i, (n i : ℝ) * (a i).re) :
    D - (∑ i, (n i : ℝ)^2) ≤ 2 * ε ∧ (∑ i, ‖a i - (n i : ℂ)‖^2) ≤ 2 * ε := by
  have h : 0 ≤ ∑ i, ‖a i - (n i : ℂ)‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith [defect D n a]

/-- Integer dimensions leave no unused direction at accuracy below one half. -/
theorem full {D : ℕ} {ε : ℝ} {n : I → ℕ} {a : I → ℂ}
    (dim : (∑ i, (n i)^2) ≤ D) (norm : (∑ i, ‖a i‖^2) ≤ (D : ℝ))
    (attain : (D : ℝ) - ε ≤ ∑ i, (n i : ℝ) * (a i).re) (eps : 2 * ε < 1) :
    (∑ i, (n i)^2) = D := by
  have hd : (∑ i, (n i : ℝ)^2) ≤ (D : ℝ) := by exact_mod_cast dim
  refine dim.antisymm (le_of_not_gt fun h => ?_)
  have h' : (∑ i, (n i : ℝ)^2) + 1 ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith [(bound hd norm attain).1]

theorem exact_coefficients {D : ℝ} {n : I → ℕ} {a : I → ℂ}
    (dim : (∑ i, (n i : ℝ)^2) ≤ D) (norm : (∑ i, ‖a i‖^2) ≤ D)
    (attain : D ≤ ∑ i, (n i : ℝ) * (a i).re) :
    (∑ i, (n i : ℝ)^2) = D ∧ (∑ i, ‖a i‖^2) = D ∧ ∀ i, a i = (n i : ℂ) := by
  obtain ⟨h₁,h₂⟩ := bound (ε := 0) dim norm (by simpa using attain)
  have h : (∑ i, ‖a i - (n i : ℂ)‖^2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨by linarith, by linarith [defect D n a], fun i => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h i (Finset.mem_univ i)
  simpa [sub_eq_zero] using hi

theorem split_label {c d x : ℂ} (hx : x ≠ 0) (sep : c ≠ d)
    (h : c * x = d * x) : False := sep (mul_right_cancel₀ hx h)

/-- The comparison may live on any compact topological group.
    The limit along positive powers determines every integer power. -/
theorem powers {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] {E : Type*} [TopologicalSpace E] [T2Space E] {b : E}
    (x : G) {F : G → E} (c : Continuous F)
    (h : Tendsto (fun k : ℕ => F (x ^ k)) atTop (𝓝 b)) (j : ℤ) :
    F (x ^ j) = b := by
  obtain ⟨u,le,t⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_self_zpow_atTop_pow x j)
  exact tendsto_nhds_unique ((c.tendsto _).comp t) (h.mono_left le)

theorem unit_sum {a z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (h : Tendsto (fun k : ℕ => ∑ i, a i * z i ^ k) atTop (𝓝 0)) (j : ℕ) :
    (∑ i, a i * z i ^ j) = 0 := by
  let x : I → Circle := fun i => ⟨z i, mem_sphere_zero_iff_norm.2 (hz i)⟩
  let F : (I → Circle) → ℂ := fun w => ∑ i, a i * (w i : ℂ)
  have c : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  have h' : Tendsto (fun k : ℕ => F (x ^ k)) atTop (𝓝 0) := h
  have s := powers x c h' (j : ℤ)
  rw [zpow_natCast] at s
  exact s

/-- Equality for two power sums, allowing coincidences and repeated roots. -/
theorem compare_sums {J : Type*} [Fintype J] {a z : I → ℂ} {b w : J → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : Tendsto (fun k : ℕ => (∑ i, a i * z i ^ k) - ∑ i, b i * w i ^ k)
      atTop (𝓝 0)) (j : ℕ) :
    (∑ i, a i * z i ^ j) = ∑ i, b i * w i ^ j := by
  let c : I ⊕ J → ℂ := Sum.elim a (-b)
  let y : I ⊕ J → ℂ := Sum.elim z w
  have hy : ∀ i, ‖y i‖ = 1 := by rintro (i|i); exact hz i; exact hw i
  have eq (k : ℕ) : (∑ i, c i * y i ^ k) = (∑ i, a i * z i ^ k) - ∑ i, b i * w i ^ k := by
    simp [c, y, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]
  exact sub_eq_zero.mp ((eq j).symm.trans (unit_sum hy (a := c) (by simpa only [eq] using h) j))

end TraceRigidity
