import PowerSpectra
import LocalTable
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision

/-! Euler polynomials encode multisets of units, over an arbitrary field. -/
set_option autoImplicit false
open Polynomial
noncomputable section
namespace LocalSpectra
variable {K : Type*} [Field K]

def line (x : Kˣ) : K[X] := 1 - C (x : K) * X
def euler (A : Multiset Kˣ) : K[X] := (A.map line).prod

@[simp] lemma euler_zero : euler (0 : Multiset Kˣ) = 1 := by simp [euler]
@[simp] lemma euler_cons (x : Kˣ) (A : Multiset Kˣ) :
    euler (x ::ₘ A) = line x * euler A := by simp [euler]
@[simp] lemma line_unit (x : Kˣ) : constantCoeff (line x) = 1 := by simp [line]
lemma line_ne (x : Kˣ) : line x ≠ 0 := by
  intro h
  have h' := line_unit x
  rw [h,map_zero] at h'
  exact zero_ne_one h'

lemma euler_unit (A : Multiset Kˣ) : (euler A).coeff 0 = 1 := by
  change constantCoeff (euler A) = 1
  induction A using Multiset.induction_on with
  | empty => rw [euler_zero, map_one]
  | cons x A ih => rw [euler_cons, map_mul, line_unit, ih, one_mul]

lemma degree_le (A : Multiset Kˣ) : (euler A).natDegree ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    rw [euler_cons, Multiset.card_cons, Nat.add_comm]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ih)
    unfold line
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_C_mul_X _ x.ne_zero]; simp)

lemma line_at (x y : Kˣ) : (line x).eval (y : K)⁻¹ = 0 ↔ x = y := by
  rw [line,eval_sub,eval_one,eval_mul,eval_C,eval_X,sub_eq_zero,eq_comm,
      ← div_eq_mul_inv,div_eq_one_iff_eq y.ne_zero,Units.val_inj]

theorem euler_at (A : Multiset Kˣ) (x : Kˣ) :
    (euler A).eval (x : K)⁻¹ = 0 ↔ x ∈ A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons y A ih =>
    rw [euler_cons,eval_mul,mul_eq_zero,line_at,ih,Multiset.mem_cons,eq_comm (a := y)]

theorem euler_injective : Function.Injective (euler (K := K)) := by
  intro A B
  induction A using Multiset.induction_on generalizing B with
  | empty =>
    intro h
    induction B using Multiset.induction_on with
    | empty => rfl
    | cons x B _ =>
      have e := (euler_at (x ::ₘ B) x).mpr (Multiset.mem_cons_self _ _)
      rw [← h,euler_zero,eval_one] at e
      exact (one_ne_zero e).elim
  | cons x A ih =>
    intro h
    have e := (euler_at (x ::ₘ A) x).mpr (Multiset.mem_cons_self _ _)
    rw [h] at e
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem ((euler_at B x).mp e)
    rw [euler_cons,euler_cons] at h
    rw [ih (mul_left_cancel₀ (line_ne x) h)]

#print axioms euler_unit
#print axioms degree_le
#print axioms euler_injective
end LocalSpectra
