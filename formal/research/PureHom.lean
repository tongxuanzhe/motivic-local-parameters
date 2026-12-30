import PureEquivariance
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-! The sl₂ triple and Weil conjugation on the space of off-diagonal blocks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace PureWD

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def post (W : Type*) [AddCommGroup W] [Module K W] (f : Module.End K U) :
    Module.End K (W →ₗ[K] U) where
  toFun x := f.comp x
  map_add' x y := by ext v; simp
  map_smul' a x := by ext v; simp

def pre (U : Type*) [AddCommGroup U] [Module K U] (g : Module.End K W) :
    Module.End K (W →ₗ[K] U) where
  toFun x := x.comp g
  map_add' x y := by ext v; simp
  map_smul' a x := by ext v; simp

def gap (f : Module.End K U) (g : Module.End K W) :
    Module.End K (W →ₗ[K] U) := post W f - pre U g

theorem gap_apply (f : Module.End K U) (g : Module.End K W) (x : W →ₗ[K] U) (v : W) :
    gap f g x v = f (x v) - x (g v) := rfl

theorem post_pow (f : Module.End K U) (x : W →ₗ[K] U) (v : W) (n : ℕ) :
    ((post W f)^n) x v = (f^n) (x v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ' f, Module.End.mul_apply]
    exact congrArg f ih

theorem pre_pow (g : Module.End K W) (x : W →ₗ[K] U) (v : W) (n : ℕ) :
    ((pre U g)^n) x v = x ((g^n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ g, Module.End.mul_apply]
    exact ih (g v)

theorem nil_gap {f : Module.End K U} {g : Module.End K W}
    (hf : IsNilpotent f) (hg : IsNilpotent g) : IsNilpotent (gap f g) := by
  have h : Commute (post W f) (pre U g) := by
    change post W f * pre U g = pre U g * post W f
    ext x v
    rfl
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine h.isNilpotent_sub ⟨m, ?_⟩ ⟨n, ?_⟩
  · ext x v; rw [post_pow, hm]; rfl
  · ext x v; rw [pre_pow, hn, LinearMap.zero_apply, map_zero]; rfl

def onHom (A : Triple K U) (B : Triple K W) : Triple K (W →ₗ[K] U) where
  E := gap A.E B.E
  F := gap A.F B.F
  H := gap A.H B.H
  raise x := by
    ext v
    simp only [gap_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      A.raise, B.raise, map_add, map_smul]
    module
  lower x := by
    ext v
    simp only [gap_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      A.lower, B.lower, map_smul]
    module
  comm x := by
    ext v
    simp only [gap_apply, LinearMap.sub_apply, map_sub, A.comm, B.comm]
    module

def conj (l : U ≃ₗ[K] U) (r : W ≃ₗ[K] W) : Module.End K (W →ₗ[K] U) :=
  post W l.toLinearMap * pre U r.symm.toLinearMap

theorem conj_apply (l : U ≃ₗ[K] U) (r : W ≃ₗ[K] W) (x : W →ₗ[K] U) (v : W) :
    conj l r x v = l (x (r.symm v)) := rfl

theorem scale_gap {l : U ≃ₗ[K] U} {r : W ≃ₗ[K] W}
    {f : Module.End K U} {g : Module.End K W} {c : K}
    (hl : ∀ v, l (f v) = c • f (l v)) (hr : ∀ v, r (g v) = c • g (r v))
    (x : W →ₗ[K] U) : conj l r (gap f g x) = c • gap f g (conj l r x) := by
  ext v
  have hh : g (r.symm v) = c • r.symm (g v) := by
    apply r.injective
    rw [hr, r.apply_symm_apply, map_smul, r.apply_symm_apply]
  rw [LinearMap.smul_apply, gap_apply, conj_apply, gap_apply, map_sub, hl, hh,
    map_smul, map_smul, smul_sub, conj_apply, conj_apply]

#print axioms nil_gap
#print axioms onHom
#print axioms scale_gap
end PureWD
