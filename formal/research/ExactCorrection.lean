import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Two exceptional directions. The correction-square identity is an equality
in a commutative ring. In particular the ring can have zero divisors.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Polynomial
namespace ExactCorrection
variable {R : Type*} [CommRing R]

theorem divided (p : R[X]) (u : R) :
    ∃ q : R[X], (∀ e, p.eval e - p.eval u = (e-u)*q.eval e) ∧
      q.eval u = (derivative p).eval u := by
  obtain ⟨q, h⟩ := X_sub_C_dvd_sub_C_eval (a := u) (p := p)
  refine ⟨q, fun e => ?_, ?_⟩
  · simpa only [eval_sub, eval_X, eval_mul, eval_C] using
      congrArg (fun w : R[X] => w.eval e) h
  · have d := congrArg (fun w : R[X] => (derivative w).eval u) h
    simpa only [map_sub, derivative_C, derivative_X, derivative_mul, derivative_X_sub_C,
      eval_add, eval_sub, eval_mul, eval_one, eval_zero, eval_X, eval_C,
      sub_self, zero_mul, one_mul, sub_zero, add_zero] using d.symm

theorem correction (p : R[X]) (u e z : R)
    (h : e*p.eval e = z) (kill : e*p.eval u = 0)
    (top : e*(u*(derivative p).eval u) = 0) (hz : e*z = 0) :
    ∃ a : R, e ∣ a ∧ (u-e)*a = z ∧ a^2 = z*(derivative p).eval u := by
  obtain ⟨q,d,d0⟩ := divided p u
  obtain ⟨r,f,_⟩ := divided q u
  let a := e * (-q.eval e)
  have av : (u-e)*a = z := by
    unfold a
    linear_combination h - kill - e * d e
  refine ⟨a, ⟨_,rfl⟩, av, ?_⟩
  have vanish : a*(u*q.eval u) = 0 := by
    rw [d0]
    unfold a
    linear_combination -q.eval e * top
  calc
    a^2 = -a*e*q.eval e := by unfold a; ring
    _ = -a*e*q.eval u + e*z*r.eval e := by
      linear_combination -(a*e)*f e + e*r.eval e*av
    _ = z*q.eval u := by
      linear_combination q.eval u*av - vanish + r.eval e*hz
    _ = _ := by rw [d0]

theorem two_directions (p : R[X]) (b n y z e c : R)
    (hy : y^2 = 0) (hz : z^2 = 0)
    (rel : e*p.eval e = y*c) (apart : e*y = 0)
    (kill : e*p.eval (b+n*(y+z)) = 0)
    (top : e*((b+n*(y+z))*(derivative p).eval (b+n*(y+z))) = 0)
    (above : c*(derivative p).eval b = 0) :
    ∃ a : R, e ∣ a ∧ (b+n*(y+z)-e)*a = y*c ∧
      a^2 = n*y*z*c*(derivative (derivative p)).eval b := by
  obtain ⟨a,d,l,s⟩ := correction p (b+n*(y+z)) e (y*c) rel kill top
    (by rw [← mul_assoc, apart, zero_mul])
  refine ⟨a,d,l,?_⟩
  rw [s, show b+n*(y+z) = b+n*z+n*y by ring,
    eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow,hy,mul_zero]),
    eval_add_of_sq_eq_zero _ _ _ (by rw [mul_pow,hz,mul_zero])]
  linear_combination y*above +
    n*c*((derivative (derivative p)).eval (b+n*z))*hy

#print axioms correction
#print axioms two_directions
end ExactCorrection
