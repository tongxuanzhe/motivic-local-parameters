import MotivicXi

/-!
A general implication about meromorphic functions. It accepts the raw equality
of products, the phase symmetry and the shifted zero condition as hypotheses.
The index type can be any set of finite places. No arithmetic library is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Complex
open scoped ComplexConjugate
namespace MotivicXi

variable {ι : Type*} (P : ι → ℂ → ℂ) (G : ℂ → ℂ) (w : ℤ)
  (t : ℕ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ)

def shift (f : ℂ → ℂ) (a : ℤ) (z : ℂ) := f (z + a / 2)

/-- `P v z` is the inverse Euler factor at the unitary argument. -/
def RawCompletion : Prop :=
  ∃ μ : Multiset ℂ, (∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = G z) ∧
    (∀ x ∈ μ, 0 ≤ x.re) ∧ 0 < C ∧ ‖η‖ = 1 ∧ Differentiable ℂ (shift Λ w) ∧
    (∀ z, shift Λ w z = η * conj (shift Λ w (1 - conj z))) ∧ ∀ z : ℂ, 1 < z.re →
      HasProd (fun v => (P v z)⁻¹)
        (shift Λ w z * (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod /
          ((C : ℂ) ^ (z / 2) * ((Multiset.replicate t 0).map fun a : ℝ =>
            (z - a * I) * (z - 1 - a * I)).prod))

def Conclusion : Prop :=
    0 < C ∧ Cleared (shift Λ w) η ∧
    (∀ z, MeromorphicAt (full (shift Λ w) t) z) ∧
    (∀ z, z ≠ 0 → z ≠ 1 → AnalyticAt ℂ (full (shift Λ w) t) z) ∧
    meromorphicOrderAt (full (shift Λ w) t) 0 = ((-(t : ℤ) : ℤ) : WithTop ℤ) ∧
    meromorphicOrderAt (full (shift Λ w) t) 1 = ((-(t : ℤ) : ℤ) : WithTop ℤ) ∧
    (∀ z, full (shift Λ w) t z = η * conj (full (shift Λ w) t (1 - conj z))) ∧
    (∀ z : ℂ, 1 < z.re → HasProd (fun v => (P v z)⁻¹)
      (finiteL (shift Λ w) G t C z)) ∧
    (∀ z, MeromorphicAt (finiteL (shift Λ w) G t C) z) ∧
    (∀ z, z ≠ 0 → z ≠ 1 → AnalyticAt ℂ (finiteL (shift Λ w) G t C) z) ∧
    meromorphicOrderAt (finiteL (shift Λ w) G t C) 1 =
      ((-(t : ℤ) : ℤ) : WithTop ℤ) ∧
    (∀ z : ℂ, 0 < z.re → z.re < 1 →
      meromorphicOrderAt (finiteL (shift Λ w) G t C) z =
        meromorphicOrderAt (shift Λ w) z) ∧
    (∀ z : ℂ, 0 < z.re → z.re < 1 → finiteL (shift Λ w) G t C z = 0 →
      z.re = 1 / 2)

theorem extract
    (h : RawCompletion P G w t C η Λ)
    (hzeros : ∀ s, Λ s = 0 → s.re = ((w : ℝ) + 1) / 2) :
    Conclusion P G w t C η Λ := by
  obtain ⟨μ, hG, hμ, hC, hη, hΛ, hfe, he⟩ := h
  have hx : Cleared (shift Λ w) η := ⟨hΛ, hη, hfe, shift_line hzeros⟩
  have harch : G = fun z => (μ.map fun x => Complex.Gammaℝ (z + x)).prod :=
    funext (fun z => (hG z).symm)
  have hgan : Differentiable ℂ (fun s => (G s)⁻¹) := by
    rw [harch]
    exact inverse_arch_analytic μ
  have hn : ∀ z : ℂ, 0 < z.re → G z ≠ 0 := by
    rw [harch]
    exact fun _ hz => arch_nonzero μ hμ hz
  refine ⟨hC, hx, hx.full_meromorphic t,
    fun _ h₀ h₁ => hx.full_analytic t h₀ h₁, hx.order_zero t, hx.order_one t,
    hx.full_symmetry t, ?_, finiteL_meromorphic hx hC hgan t,
    fun _ h₀ h₁ => finiteL_analytic hx hC hgan t h₀ h₁, ?_, ?_, ?_⟩
  · intro z hz
    exact product_normalization (μ := μ) (hG z) (he z hz)
  · rw [finiteL_order hC hgan t (hn 1 (by simp)), hx.order_one t]
  · intro z h₀ h₁
    have hz0 : z ≠ 0 := by intro e; simp [e] at h₀
    have hz1 : z ≠ 1 := by intro e; simp [e] at h₁
    rw [finiteL_order hC hgan t (hn z h₀), full_order hz0 hz1]
  · intro z h₀ h₁ hzero
    have hz0 : z ≠ 0 := by intro e; simp [e] at h₀
    have hz1 : z ≠ 1 := by intro e; simp [e] at h₁
    exact hx.line z ((finiteL_eq_zero_iff hC hz0 hz1 (hn z h₀)).mp hzero)

end MotivicXi
