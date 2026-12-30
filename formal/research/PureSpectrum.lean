import PureRaising
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-! Derive the internal degree and equivariance from a central Frobenius
power, its eigenvectors, and the absolute weight of each eigenvalue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PureWD
variable {K U W I : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def eigenvectors (q : U ≃ₗ[K] U) : Set U := {x | ∃ a : K, a ≠ 0 ∧ q x = a • x}

structure ChainData (A : Triple K U) (l : I → U ≃ₗ[K] U)
    (c : I → K) (p : I) (wt : K → K) (w : K) : Prop where
  nilF : IsNilpotent A.F
  nilE : IsNilpotent A.E
  down : ∀ i x, l i (A.F x) = c i • A.F (l i x)
  central : ∀ i x, l p (l i x) = l i (l p x)
  spans : Submodule.span K (eigenvectors (l p)) = ⊤
  grading : ∀ x a, a ≠ 0 → l p x = a • x → A.H x = (wt a - w) • x

variable {A : Triple K U} {B : Triple K W} {l : I → U ≃ₗ[K] U}
  {r : I → W ≃ₗ[K] W} {c : I → K} {p : I} {wt : K → K} {u v : K}

theorem ChainData.commutes (a : ChainData A l c p wt u) (i : I) :
    ∀ x, l i (A.H x) = A.H (l i x) := by
  have he : (l i).toLinearMap.comp A.H = A.H.comp (l i).toLinearMap := by
    apply LinearMap.ext_on a.spans
    intro x hx
    obtain ⟨t, ht, e⟩ := hx
    change l i (A.H x) = A.H (l i x)
    rw [a.grading x t ht e, map_smul]
    exact (a.grading (l i x) t ht (by rw [a.central, e, map_smul])).symm
  exact fun x => LinearMap.congr_fun he x

theorem ChainData.covariant [CharZero K] (a : ChainData A l c p wt u)
    (hc : ∀ i, c i ≠ 0) : Covariant A l c :=
  ⟨a.nilF, a.down, fun i => A.force_up a.nilE (hc i) (a.commutes i) (a.down i)⟩

theorem gap_grade (a : ChainData A l c p wt u) (d : ChainData B r c p wt v)
    (hc : c p ≠ 0) (shift : ∀ z : K, z ≠ 0 → wt (c p*z) = wt z - 2)
    (b : W →ₗ[K] U) (hb : ∀ y, l p (b y) = c p • b (r p y)) :
    gap A.H B.H b = (v-u-2) • b := by
  apply LinearMap.ext_on d.spans
  intro y hy
  obtain ⟨z, hz, e⟩ := hy
  have h : l p (b y) = (c p*z) • b y := by rw [hb, e, map_smul, smul_smul]
  rw [gap_apply, a.grading (b y) _ (mul_ne_zero hc hz) h,
    d.grading y z hz e, shift z hz, map_smul, LinearMap.smul_apply]
  module

theorem split_spectral [CharZero K] (a : ChainData A l c p wt u)
    (d : ChainData B r c p wt v) (hc : ∀ i, c i ≠ 0)
    (shift : ∀ z : K, z ≠ 0 → wt (c p*z) = wt z - 2)
    (b : W →ₗ[K] U) (h : ∀ i y, l i (b y) = c i • b (r i y))
    {k : ℕ} (hk : u + 1 = v + k) :
    ∃ T : ((U × W) ≃ₗ[K] (U × W)),
      (∀ x, T (x, 0) = (x, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
      (∀ i (x : U × W), T (l i x.1, r i x.2) = (l i (T x).1, r i (T x).2)) ∧
      ∀ x, T (block A.F B.F b x) = block A.F B.F 0 (T x) := by
  apply PureWD.split A B l r c hc (a.covariant hc) (d.covariant hc) b h k
  rw [gap_grade a d (hc p) shift b (h p)]
  have hs : v-u-2 = -((k:K)+1) := by linear_combination -hk
  rw [hs]

#print axioms ChainData.commutes
#print axioms ChainData.covariant
#print axioms gap_grade
#print axioms split_spectral
end PureWD
