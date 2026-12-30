import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Module
import Mathlib.Data.Nat.Cast.Field

/-! Explicit right inverse of a lowering operator in negative degree.
Only the displayed commutator laws and local nilpotence on b are needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace PureWD
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

structure Triple (K M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  E : Module.End K M
  F : Module.End K M
  H : Module.End K M
  raise : ∀ x, H (E x) = E (H x) + (2:K) • E x
  lower : ∀ x, H (F x) = F (H x) - (2:K) • F x
  comm : ∀ x, F (E x) = E (F x) - H x

namespace Triple
variable (T : Triple K M)

theorem lower_weight {v : M} {a : K} (hv : T.H v = a • v) (j : ℕ) :
    T.H ((T.F^j) v) = (a - 2*(j:K)) • (T.F^j) v := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, T.lower, ih, map_smul]
    push_cast
    module

theorem move {v : M} {a : K} (hv : T.H v = a • v) (j : ℕ) :
    T.F ((T.E^(j+1)) v) =
      (T.E^(j+1)) (T.F v) - (((j:K)+1)*(a+j)) • (T.E^j) v := by
  induction j generalizing v a with
  | zero => simp [T.comm, hv]
  | succ j ih =>
    have he : T.H (T.E v) = (a+2) • T.E v := by
      rw [T.raise, hv, map_smul, add_smul]
    have h₁ : (T.E^j) (T.E v) = (T.E^(j+1)) v := by rw [pow_succ]; rfl
    have h₂ : (T.E^(j+1)) (T.E (T.F v)) = (T.E^(j+1+1)) (T.F v) := by
      rw [pow_succ T.E (j+1)]; rfl
    conv_lhs => rw [pow_succ T.E (j+1), Module.End.mul_apply]
    rw [ih he, T.comm, hv,
      map_sub, map_smul, h₁, h₂]
    push_cast
    module

def den (k j : ℕ) : K := ((j:K)+1)*((k:K)+j+1)

theorem step {b : M} {k : ℕ} (hb : T.H b = -((k:K)+1) • b) (j : ℕ) :
    T.F ((T.E^(j+1)) ((T.F^j) b)) =
    (T.E^(j+1)) ((T.F^(j+1)) b) + den (K := K) k j • (T.E^j) ((T.F^j) b) := by
  rw [T.move (T.lower_weight hb j) j, pow_succ' T.F j, Module.End.mul_apply]
  unfold den
  module

/-- solve n j evaluates the length n tail beginning with the j-th summand. -/
def solve (b : M) (k : ℕ) : ℕ → ℕ → M
  | 0, _ => 0
  | n+1, j => (den (K := K) k j)⁻¹ • ((T.E^(j+1)) ((T.F^j) b) - solve b k n (j+1))

theorem solve_mem {b : M} {S : Submodule K M}
    (h : ∀ j : ℕ, (T.E^(j+1)) ((T.F^j) b) ∈ S) (k n j : ℕ) :
    T.solve b k n j ∈ S := by
  induction n generalizing j with
  | zero => exact S.zero_mem
  | succ n ih =>
    rw [solve]
    exact S.smul_mem _ (S.sub_mem (h j) (ih (j+1)))

variable [CharZero K]

theorem den_ne (k j : ℕ) : den (K := K) k j ≠ 0 := by
  unfold den
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero j
  · exact_mod_cast Nat.succ_ne_zero (k+j)

theorem solve_tail {b : M} {k : ℕ} (hb : T.H b = -((k:K)+1) • b)
    (n j : ℕ) (hn : (T.F^(j+n)) b = 0) :
    T.F (T.solve b k n j) = (T.E^j) ((T.F^j) b) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero] at hn
    rw [solve, map_zero, hn, map_zero]
  | succ n ih =>
    have hn' : (T.F^(j+1+n)) b = 0 := by
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact hn
    rw [solve, map_smul, map_sub, T.step hb, ih (j+1) hn',
      add_sub_cancel_left, inv_smul_smul₀ (den_ne k j)]

theorem right_inverse {b : M} {k n : ℕ} (hb : T.H b = -((k:K)+1) • b)
    (hn : (T.F^n) b = 0) : T.F (T.solve b k n 0) = b := by
  simpa using T.solve_tail hb n 0 (by simpa)

#print axioms move
#print axioms step
#print axioms solve_mem
#print axioms right_inverse
end Triple
end PureWD
