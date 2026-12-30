import FlagShift
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NoncommRing

/-! The odd-power generation step in an arbitrary associative algebra. -/
set_option autoImplicit false
noncomputable section
namespace DworkFlag
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

def bracket (x y : A) := x*y-y*x

omit [CharZero K] in
theorem power_derivation (x f : A) (r : K) (a : ℕ)
    (hf : bracket x f = r • f^(a+1)) (k : ℕ) :
    bracket x (f^k) = ((k:K)*r) • f^(k+a) := by
  induction k with
  | zero => simp [bracket]
  | succ k ih =>
    have h : bracket x (f^(k+1)) =
        bracket x (f^k)*f + f^k*bracket x f := by
      rw [pow_succ]
      unfold bracket
      noncomm_ring
    rw [h,ih,hf,smul_mul_assoc,mul_smul_comm,← pow_succ,← pow_add]
    rw [show k+(a+1) = k+a+1 by omega,show k+1+a = k+a+1 by omega,
      ← add_smul,Nat.cast_succ,add_mul,one_mul]

omit [CharZero K] in
theorem cubic (e f : A) (hf : bracket (bracket e f) f = (-2:K) • f)
    (k : ℕ) :
    bracket (bracket e (f^3)) (f^k) = ((k:K)*(-6)) • f^(k+2) := by
  apply power_derivation _ _ (-6:K) 2 _ k
  have hz : bracket (bracket e (f^3)) f = bracket (bracket e f) (f^3) := by
    unfold bracket
    noncomm_ring
  rw [hz,power_derivation _ _ (-2:K) 0 (by simpa using hf)]
  norm_num

theorem generate_odd (e f : A) (L : Submodule K A)
    (hf : bracket (bracket e f) f = (-2:K) • f)
    (hL : ∀ a ∈ L, ∀ b ∈ L, bracket a b ∈ L)
    (he : e ∈ L) (h1 : f ∈ L) (h3 : f^3 ∈ L) (j : ℕ) :
    f^(2*j+1) ∈ L := by
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    have h := hL _ (hL e he _ h3) _ ih
    rw [cubic e f hf] at h
    have hn : (((2*j+1:ℕ):K)*(-6)) ≠ 0 := by
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (by omega)
      · norm_num
    have ht := L.smul_mem ((((2*j+1:ℕ):K)*(-6))⁻¹) h
    rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at ht
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    exact ht

end DworkFlag
#print axioms DworkFlag.power_derivation
#print axioms DworkFlag.cubic
#print axioms DworkFlag.generate_odd
