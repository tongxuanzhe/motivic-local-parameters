import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-!
The cross-multiplication step in (13654), for arbitrary coefficient fields.
The two unknown complementary factors need not have a degree bound.
-/
set_option autoImplicit false
open Polynomial

namespace TwistSeparation
variable {K : Type*} [Field K]

theorem rotation_coeff (P : K[X]) (z : K) (i : ℕ) :
    (P.comp (C z * X)).coeff i = P.coeff i * z ^ i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow,
        ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases h : i = n <;> simp [h]

theorem first_product (P Q : K[X]) {n : ℕ}
    (prev : ∀ j < n, P.coeff j = 0) (unit : Q.coeff 0 = 1) :
    (P * Q).coeff n = P.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
  have h : (∑ j ∈ Finset.range n, P.coeff j * Q.coeff (n - j)) = 0 := by
    exact Finset.sum_eq_zero (fun j hj => by rw [prev j (Finset.mem_range.mp hj), zero_mul])
  simp [h, unit]

theorem rotation_unique {P Q : K[X]} {D : ℕ} {z : K}
    (hp : P.coeff 0 = 1) (hq : Q.coeff 0 = 1)
    (dp : P.natDegree ≤ D) (dq : Q.natDegree ≤ D)
    (hz : ∀ n : ℕ, 0 < n → n ≤ D → z ^ n ≠ 1)
    (cross : P.comp (C z * X) * Q = P * Q.comp (C z * X)) :
    P = Q := by
  have hh : (P - Q).comp (C z * X) * Q = (P - Q) * Q.comp (C z * X) := by
    rw [sub_comp, sub_mul, sub_mul, cross, mul_comm (Q.comp _)]
  have hq' : (Q.comp (C z * X)).coeff 0 = 1 := by simp [rotation_coeff, hq]
  have h : ∀ n, (P - Q).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, hp, hq]
      by_cases hD : n ≤ D
      · have ih' : ∀ j < n, ((P - Q).comp (C z * X)).coeff j = 0 := by
          intro j hj
          rw [rotation_coeff, ih j hj, zero_mul]
        have step := congrArg (fun R : K[X] => R.coeff n) hh
        change ((P - Q).comp (C z * X) * Q).coeff n =
          ((P - Q) * Q.comp (C z * X)).coeff n at step
        rw [first_product _ _ ih' hq, first_product _ _ ih hq', rotation_coeff] at step
        by_contra hne
        apply hz n (Nat.pos_of_ne_zero hn) hD
        exact mul_left_cancel₀ hne (step.trans (mul_one _).symm)
      · have nlt : D < n := lt_of_not_ge hD
        rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt dp nlt),
            coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt dq nlt), sub_zero]
  exact sub_eq_zero.mp (Polynomial.ext (fun n => (h n).trans (coeff_zero n).symm))

theorem two_probes {P Q A B : K[X]} {D : ℕ} {z : K}
    (hp : P.coeff 0 = 1) (hq : Q.coeff 0 = 1)
    (dp : P.natDegree ≤ D) (dq : Q.natDegree ≤ D)
    (hz : ∀ n : ℕ, 0 < n → n ≤ D → z ^ n ≠ 1)
    (hb : B ≠ 0) (first : P * A = Q * B)
    (second : P.comp (C z * X) * A = Q.comp (C z * X) * B) :
    P = Q := by
  apply rotation_unique hp hq dp dq hz
  apply mul_right_cancel₀ hb
  calc
    _ = P.comp (C z * X) * (Q * B) := mul_assoc _ _ _
    _ = P.comp (C z * X) * (P * A) := by rw [first]
    _ = P * (P.comp (C z * X) * A) := by ring
    _ = P * (Q.comp (C z * X) * B) := by rw [second]
    _ = _ := (mul_assoc _ _ _).symm

end TwistSeparation
