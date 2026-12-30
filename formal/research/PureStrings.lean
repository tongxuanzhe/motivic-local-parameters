import PureSpectrum
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.NormNum

/-! Produce the entire sl₂ triple from a Jordan basis for N. There is no
choice of an equivariant splitting of the strings in the input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Module
namespace PureWD
variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
variable {J : Type*} {m : J → ℕ}
abbrev Slots {J : Type*} (m : J → ℕ) := Σ j, Fin (m j + 1)

namespace Strings
variable (b : Basis (Slots m) K U)

def x (i : J) (j : ℕ) : U :=
  if h : j < m i + 1 then b ⟨i, ⟨j,h⟩⟩ else 0

theorem basis_x (i : J) (j : Fin (m i + 1)) : b ⟨i,j⟩ = x b i j.val := by
  simp [x, j.isLt]

def grade : Module.End K U :=
  b.constr K (fun q => ((m q.1:K) - 2*(q.2.val:K)) • b q)

def up : Module.End K U :=
  b.constr K (fun q => ((q.2.val:K) * ((m q.1:K)+1-q.2.val)) • x b q.1 (q.2.val-1))

theorem grade_x (i : J) (j : ℕ) :
    grade b (x b i j) = ((m i:K) - 2*(j:K)) • x b i j := by
  by_cases h : j < m i + 1
  · simp [grade, x, h, Basis.constr_basis]
  simp [x,h]

theorem up_zero (i : J) : up b (x b i 0) = 0 := by
  simp [up, x, Basis.constr_basis]

theorem up_x (i : J) (j : ℕ) :
    up b (x b i (j+1)) = (((j:K)+1) * ((m i:K)-j)) • x b i j := by
  by_cases h : j < m i
  · have hs : j+1 < m i + 1 := Nat.succ_lt_succ h
    rw [x, dite_eq_left hs, up, Basis.constr_basis]
    simp
  have hs : ¬ j+1 < m i + 1 := by omega
  by_cases e : j = m i
  · simp [x, e]
  have ht : ¬ j < m i + 1 := by omega
  simp [x, hs, ht]

theorem up_kills (i : J) (j n : ℕ) (h : j < n) :
    ((up b)^n) (x b i j) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases j with
    | zero => rw [up_zero, map_zero]
    | succ j => rw [up_x, map_smul, ih j (by omega), smul_zero]

theorem up_nil (L : ℕ) (h : ∀ i, m i < L) : IsNilpotent (up b) := by
  refine ⟨L, b.ext ?_⟩
  rintro ⟨i,j⟩
  rw [LinearMap.zero_apply, basis_x, up_kills]
  exact lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (h i)

theorem as_maps {f g : Module.End K U}
    (h : ∀ i j, f (x b i j) = g (x b i j)) : ∀ y, f y = g y := by
  have e : f = g := by
    apply b.ext
    rintro ⟨i,j⟩
    rw [basis_x]
    exact h _ _
  rw [e]
  exact fun _ => rfl

variable (F : Module.End K U)

def triple (hf : ∀ i j, F (x b i j) = x b i (j+1)) : Triple K U where
  E := up b
  F := F
  H := grade b
  raise := by
    apply as_maps b (f := grade b * up b) (g := up b * grade b + (2:K) • up b)
    intro i j
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, grade_x, map_smul]
    cases j with
    | zero => rw [up_zero]; simp
    | succ j =>
      rw [up_x, map_smul, grade_x]
      push_cast
      module
  lower := by
    apply as_maps b (f := grade b * F) (g := F * grade b - (2:K) • F)
    intro i j
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hf, grade_x, map_smul]
    push_cast
    module
  comm := by
    apply as_maps b (f := F * up b) (g := up b * F - grade b)
    intro i j
    simp only [Module.End.mul_apply, LinearMap.sub_apply, hf, grade_x, up_x]
    cases j with
    | zero =>
      rw [up_zero, map_zero]
      push_cast
      module
    | succ j =>
      rw [up_x, map_smul, hf]
      push_cast
      module

#print axioms up_nil
#print axioms triple
end Strings
end PureWD
