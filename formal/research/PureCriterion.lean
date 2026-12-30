import PureStrings
import Mathlib.LinearAlgebra.Basis.Basic

/-! All algebraic inputs to the splitting theorem from pure strings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Module
namespace PureWD
variable {K U W I : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem coord_diagonal {J : Type*} (d : Basis J K U) (P : Module.End K U)
    (a : J → K) (h : ∀ j, P (d j) = a j • d j) (y : U) (i : J) :
    d.coord i (P y) = a i * d.coord i y := by
  classical
  have hc : (d.coord i).comp P = a i • d.coord i := by
    apply d.ext
    intro j
    by_cases e : j = i
    · subst j; simp [h]
    · simp [h, Basis.coord_apply, e]
  exact LinearMap.congr_fun hc y

theorem identified_grading {J : Type*} (d : Basis J K U)
    (P H : Module.End K U) (a : J → K) (hP : ∀ j, P (d j) = a j • d j)
    (f : K → K) (hH : ∀ j, H (d j) = f (a j) • d j)
    (y : U) (z : K) (hy : P y = z • y) : H y = f z • y := by
  apply d.ext_elem_iff.mpr
  intro i
  change d.coord i (H y) = d.coord i (f z • y)
  rw [coord_diagonal d H (fun j => f (a j)) hH, map_smul, smul_eq_mul]
  by_cases hc : d.coord i y = 0
  · simp [hc]
  have e := coord_diagonal d P a hP y i
  rw [hy, map_smul, smul_eq_mul] at e
  rw [mul_right_cancel₀ hc e]

open Strings

/-- Only one central power is required to act diagonally in this basis. -/
def PureStrings (F : Module.End K U) (P : U ≃ₗ[K] U) (wt : K → K) (w : K) : Prop :=
  ∃ (J : Type) (m : J → ℕ) (d : Basis (Slots m) K U) (L : ℕ) (a : Slots m → K),
    (∀ i, m i < L) ∧ (∀ i j, F (x d i j) = x d i (j+1)) ∧
    (∀ q, a q ≠ 0) ∧ (∀ q, P (d q) = a q • d q) ∧
    (∀ q, wt (a q) = w + (m q.1:K) - 2*(q.2.val:K))

structure WeilData (F : Module.End K U) (l : I → U ≃ₗ[K] U)
    (c : I → K) (p : I) : Prop where
  nil : IsNilpotent F
  down : ∀ i y, l i (F y) = c i • F (l i y)
  central : ∀ i y, l p (l i y) = l i (l p y)

variable {F : Module.End K U} {G : Module.End K W} {l : I → U ≃ₗ[K] U}
  {r : I → W ≃ₗ[K] W} {c : I → K} {p : I} {wt : K → K} {u v : K}

theorem obtain_triple (hp : PureStrings F (l p) wt u) (we : WeilData F l c p) :
    ∃ A : Triple K U, A.F = F ∧ ChainData A l c p wt u := by
  obtain ⟨J, m, d, L, a, hL, hF, hnz, ha, hw⟩ := hp
  refine ⟨triple d F hF, rfl, we.nil, up_nil d L hL, we.down, we.central, ?_, ?_⟩
  · apply top_unique
    rw [← d.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨a i, hnz i, ha i⟩
  · intro y z _ hy
    refine identified_grading d (l p).toLinearMap (grade d) a ha
      (fun t => wt t - u) ?_ y z hy
    intro j
    rw [hw]
    unfold grade
    rw [Basis.constr_basis]
    module

theorem split_pure [CharZero K] (hp : PureStrings F (l p) wt u)
    (hq : PureStrings G (r p) wt v) (hl : WeilData F l c p) (hr : WeilData G r c p)
    (hc : ∀ i, c i ≠ 0) (shift : ∀ z : K, z ≠ 0 → wt (c p*z) = wt z - 2)
    (b : W →ₗ[K] U) (h : ∀ i y, l i (b y) = c i • b (r i y))
    {k : ℕ} (hk : u + 1 = v + k) :
    ∃ T : ((U × W) ≃ₗ[K] (U × W)),
      (∀ x, T (x, 0) = (x, 0)) ∧ (∀ x, (T x).2 = x.2) ∧
      (∀ i (x : U × W), T (l i x.1, r i x.2) = (l i (T x).1, r i (T x).2)) ∧
      ∀ x, T (block F G b x) = block F G 0 (T x) := by
  obtain ⟨A, rfl, a⟩ := obtain_triple hp hl
  obtain ⟨B, rfl, d⟩ := obtain_triple hq hr
  exact split_spectral a d hc shift b h hk

#print axioms identified_grading
#print axioms obtain_triple
#print axioms split_pure
end PureWD
