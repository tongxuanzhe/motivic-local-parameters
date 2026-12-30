import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
Analytic consequences of a pole-cleared completion. Independent of any arithmetic
library. At poles we assert orders in punctured neighbourhoods. Lean's value for
division by zero carries no analytic meaning there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace MotivicXi

def pair (s : ℂ) : ℂ := s * (s - 1)
def full (X : ℂ → ℂ) (t : ℕ) (s : ℂ) : ℂ := X s / (pair s) ^ t
def finiteL (X G : ℂ → ℂ) (t : ℕ) (C : ℝ) (s : ℂ) : ℂ :=
  full X t s / ((C : ℂ) ^ (s / 2) * G s)

structure Cleared (X : ℂ → ℂ) (η : ℂ) : Prop where
  entire : Differentiable ℂ X
  phase : ‖η‖ = 1
  symmetry : ∀ s, X s = η * conj (X (1 - conj s))
  line : ∀ s, X s = 0 → s.re = 1 / 2

theorem shift_line {w : ℤ} {Λ : ℂ → ℂ}
    (h : ∀ s, Λ s = 0 → s.re = ((w : ℝ) + 1) / 2) (z : ℂ)
    (hz : Λ (z + (w : ℂ) / 2) = 0) : z.re = 1 / 2 := by
  have a := h _ hz
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re] at a
  linarith

section
variable {X : ℂ → ℂ} {η : ℂ} (h : Cleared X η)
include h

theorem Cleared.ne_zero_at_zero : X 0 ≠ 0 := by
  intro h0
  have := h.line _ h0
  norm_num at this

theorem Cleared.ne_zero_at_one : X 1 ≠ 0 := by
  intro h1
  have := h.line _ h1
  norm_num at this

theorem Cleared.full_meromorphic (t : ℕ) (s : ℂ) :
    MeromorphicAt (full X t) s := by
  have hp : AnalyticAt ℂ pair s := by unfold pair; fun_prop
  exact (h.entire.analyticAt s).meromorphicAt.div (hp.pow t).meromorphicAt

theorem Cleared.full_analytic (t : ℕ) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ (full X t) s := by
  have hp : AnalyticAt ℂ pair s := by unfold pair; fun_prop
  have hn : pair s ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  exact (h.entire.analyticAt s).div (hp.pow t) (pow_ne_zero t hn)

theorem Cleared.order_zero (t : ℕ) :
    meromorphicOrderAt (full X t) 0 = ((-(t : ℤ) : ℤ) : WithTop ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (h.full_meromorphic t 0)).2
  refine ⟨fun z => X z / (z - 1) ^ t, ?_, ?_, ?_⟩
  · have ha : AnalyticAt ℂ (fun z : ℂ => z - 1) 0 := by fun_prop
    exact (h.entire.analyticAt 0).div (ha.pow t) (pow_ne_zero t (by simp))
  · exact div_ne_zero h.ne_zero_at_zero (pow_ne_zero t (by simp))
  · filter_upwards with z
    simp only [full, pair, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, mul_pow,
      div_eq_mul_inv, mul_inv_rev]
    ring

theorem Cleared.order_one (t : ℕ) :
    meromorphicOrderAt (full X t) 1 = ((-(t : ℤ) : ℤ) : WithTop ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (h.full_meromorphic t 1)).2
  refine ⟨fun z => X z / z ^ t, ?_, ?_, ?_⟩
  · have ha : AnalyticAt ℂ (fun z : ℂ => z) 1 := by fun_prop
    exact (h.entire.analyticAt 1).div (ha.pow t) (pow_ne_zero t (by simp))
  · exact div_ne_zero h.ne_zero_at_one (pow_ne_zero t one_ne_zero)
  · filter_upwards with z
    simp only [full, pair, smul_eq_mul, zpow_neg, zpow_natCast, mul_pow,
      div_eq_mul_inv, mul_inv_rev]
    ring

theorem Cleared.full_symmetry (t : ℕ) (z : ℂ) :
    full X t z = η * conj (full X t (1 - conj z)) := by
  have hp : conj (pair (1 - conj z)) = pair z := by
    simp only [pair, map_mul, map_sub, map_one, starRingEnd_self_apply]
    ring
  simp only [full, map_div₀, map_pow, hp, h.symmetry z, mul_div_assoc]

end

theorem arch_nonzero (μ : Multiset ℂ) (hμ : ∀ x ∈ μ, 0 ≤ x.re)
    {z : ℂ} (hz : 0 < z.re) :
    (μ.map fun x => Gammaℝ (z + x)).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp e
  exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; exact add_pos_of_pos_of_nonneg hz (hμ x hx)) he

theorem finiteL_eq_zero_iff {X G : ℂ → ℂ} {t : ℕ} {C : ℝ} (hC : 0 < C)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hG : G z ≠ 0) :
    finiteL X G t C z = 0 ↔ X z = 0 := by
  have hp : (pair z) ^ t ≠ 0 := pow_ne_zero t (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hc : (C : ℂ) ^ (z / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hC.ne'))
  simp [finiteL, full, div_eq_zero_iff, hp, mul_ne_zero hc hG]

theorem product_normalization {ι : Type*} {F : ι → ℂ} {X G : ℂ → ℂ}
    {C : ℝ} {t : ℕ} {μ : Multiset ℂ} {z : ℂ}
    (hG : (μ.map fun x => Gammaℝ (z + x)).prod = G z)
    (h : HasProd F
      (X z * (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod /
      ((C : ℂ) ^ (z / 2) * ((Multiset.replicate t 0).map fun a : ℝ =>
        (z - a * I) * (z - 1 - a * I)).prod))) :
    HasProd F (finiteL X G t C z) := by
  rw [Multiset.prod_map_inv, hG, Multiset.map_replicate, Multiset.prod_replicate] at h
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h
  convert h using 1
  simp only [finiteL, full, pair, div_eq_mul_inv, mul_inv_rev]
  ring


theorem inverse_arch_analytic (μ : Multiset ℂ) :
    Differentiable ℂ (fun z => ((μ.map fun x => Gammaℝ (z + x)).prod)⁻¹) := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | @cons x μ ih =>
    have h : Differentiable ℂ (fun z : ℂ => (Gammaℝ (z + x))⁻¹) :=
      differentiable_Gammaℝ_inv.comp (differentiable_id.add_const x)
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv_rev]
    exact ih.mul h

def reciprocal (G : ℂ → ℂ) (C : ℝ) (z : ℂ) : ℂ := ((C : ℂ) ^ (z / 2) * G z)⁻¹

theorem reciprocal_analytic {G : ℂ → ℂ} {C : ℝ} (hc : 0 < C)
    (hg : Differentiable ℂ (fun s => (G s)⁻¹)) :
    Differentiable ℂ (reciprocal G C) := by
  have hcp : Differentiable ℂ (fun s : ℂ => (C : ℂ) ^ (s / 2)) := by
    intro z
    exact (differentiableAt_id.div_const (2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hn : ∀ z : ℂ, (C : ℂ) ^ (z / 2) ≠ 0 :=
    fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
  change Differentiable ℂ (fun z : ℂ => ((C : ℂ) ^ (z / 2) * G z)⁻¹)
  simp only [mul_inv_rev]
  exact hg.mul (hcp.inv hn)

theorem finiteL_split (X G : ℂ → ℂ) (t : ℕ) (C : ℝ) :
    finiteL X G t C = reciprocal G C * full X t := by
  ext z
  simp only [finiteL, reciprocal, Pi.mul_apply, div_eq_mul_inv, mul_comm]

theorem finiteL_meromorphic {X G : ℂ → ℂ} {η : ℂ} {C : ℝ} (hx : Cleared X η)
    (hc : 0 < C) (hg : Differentiable ℂ (fun s => (G s)⁻¹)) (t : ℕ) (z : ℂ) :
    MeromorphicAt (finiteL X G t C) z := by
  rw [finiteL_split]
  exact ((reciprocal_analytic hc hg).analyticAt z).meromorphicAt.mul (hx.full_meromorphic t z)

theorem finiteL_analytic {X G : ℂ → ℂ} {η : ℂ} {C : ℝ} (hx : Cleared X η)
    (hc : 0 < C) (hg : Differentiable ℂ (fun s => (G s)⁻¹)) (t : ℕ)
    {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : AnalyticAt ℂ (finiteL X G t C) z := by
  rw [finiteL_split]
  exact ((reciprocal_analytic hc hg).analyticAt z).mul (hx.full_analytic t h0 h1)

theorem finiteL_order {X G : ℂ → ℂ} {C : ℝ} (hc : 0 < C)
    (hg : Differentiable ℂ (fun s => (G s)⁻¹)) (t : ℕ)
    {z : ℂ} (hz : G z ≠ 0) :
    meromorphicOrderAt (finiteL X G t C) z = meromorphicOrderAt (full X t) z := by
  rw [finiteL_split]
  apply meromorphicOrderAt_mul_of_ne_zero ((reciprocal_analytic hc hg).analyticAt z)
  exact inv_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))) hz)

theorem full_order {X : ℂ → ℂ} {t : ℕ} {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    meromorphicOrderAt (full X t) z = meromorphicOrderAt X z := by
  have hp : AnalyticAt ℂ pair z := by unfold pair; fun_prop
  have hn : pair z ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have he : full X t = (pair ^ t)⁻¹ * X := by
    funext s
    simp only [full, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv, mul_comm]
  rw [he]
  exact meromorphicOrderAt_mul_of_ne_zero ((hp.pow t).inv (pow_ne_zero t hn))
    (inv_ne_zero (pow_ne_zero t hn))

theorem Cleared.duality {X Y : ℂ → ℂ} {η : ℂ} (hx : Cleared X η)
    (hdual : ∀ s, Y s = conj (X (conj s))) (t : ℕ) (z : ℂ) :
    full X t z = η * full Y t (1 - z) := by
  rw [hx.full_symmetry]
  simp only [full, pair, hdual, map_div₀, map_pow, map_sub, map_mul, map_one,
    starRingEnd_self_apply]

end MotivicXi
