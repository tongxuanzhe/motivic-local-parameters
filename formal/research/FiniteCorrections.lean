import ExactCorrection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Arbitrary finite systems of pairwise disjoint exceptional directions.
The output is an exact primitive correction, with its exact square.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Polynomial Finset
namespace ExactCorrection
variable {R I : Type*} [CommRing R] [Fintype I]

theorem assemble (u t : R) (e z α b : I → R)
    (ap : Pairwise fun i j => e i * e j = 0)
    (kill : ∀ i, e i*t = 0)
    (target : u*t = ∑ i, α i * z i)
    (localData : ∀ i, ∃ a, e i ∣ a ∧ (u-e i)*a = z i ∧ a^2 = b i) :
    ∃ x : R, (u-∑ i, e i)*x = 0 ∧ x^2 = t^2 + ∑ i, (α i)^2 * b i := by
  classical
  choose a d l s using localData
  let w (i : I) := α i * a i
  have dv (i : I) : e i ∣ w i := dvd_mul_of_dvd_right (d i) _
  have diff (i j : I) (h : i ≠ j) : e i * w j = 0 := by
    obtain ⟨c,hc⟩ := dv j
    rw [hc, ←mul_assoc, ap h, zero_mul]
  have first : (∑ i, e i)*t = 0 := by rw [sum_mul]; simp [kill]
  have second (j : I) : (∑ i, e i)*w j = e j*w j := by
    rw [sum_mul, sum_eq_single j]
    · intro i _ ne
      exact diff i j ne
    · simp
  have third (i : I) : w i*t = 0 := by
    obtain ⟨c,hc⟩ := dv i
    rw [hc, mul_right_comm, kill, zero_mul]
  have fourth (j : I) : (∑ i, w i)*w j = (α j)^2 * b j := by
    rw [sum_mul, sum_eq_single j]
    · unfold w
      rw [← pow_two, mul_pow,s]
    · intro i _ ne
      obtain ⟨c,hc⟩ := dv i
      rw [hc, mul_right_comm, diff i j ne, zero_mul]
    · simp
  have base : (u-∑ i, e i)*t = u*t := by rw [sub_mul, first, sub_zero]
  refine ⟨t-∑ i, w i, ?_, ?_⟩
  · rw [mul_sub, base, target, mul_sum, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_mul, second, ←sub_mul]
    unfold w
    rw [mul_left_comm, l]
  · have no : (∑ i, w i)*t = 0 := by rw [sum_mul]; simp [third]
    have all : (∑ i, w i)^2 = ∑ i, (α i)^2 * b i := by
      rw [pow_two, mul_sum]
      exact sum_congr rfl fun i _ => fourth i
    linear_combination all - 2*no

theorem derivative_system (h n t : R) (s v e c α : I → R) (p : I → R[X])
    (u : R) (sum : ∀ i, u = h+n*(s i+v i))
    (sq : ∀ i, (s i)^2 = 0 ∧ (v i)^2 = 0)
    (rel : ∀ i, e i*(p i).eval (e i) = s i*c i)
    (ap : Pairwise fun i j => e i*e j = 0)
    (apart : ∀ i, e i*s i = 0)
    (kill : ∀ i, e i*(p i).eval u = 0)
    (top : ∀ i, e i*(u*(derivative (p i)).eval u) = 0)
    (above : ∀ i, c i*(derivative (p i)).eval h = 0)
    (zero : ∀ i, e i*t = 0)
    (target : u*t = ∑ i, α i * (s i*c i)) :
    ∃ x : R, (u-∑ i, e i)*x = 0 ∧ x^2 = t^2 +
      ∑ i, (α i)^2 * (n*s i*v i*c i*(derivative (derivative (p i))).eval h) := by
  apply assemble u t e (fun i => s i*c i) α _ ap zero target
  intro i
  rw [sum i]
  exact two_directions _ _ _ _ _ _ _ (sq i).1 (sq i).2 (rel i)
    (apart i) (by rw [← sum i]; exact kill i) (by rw [← sum i]; exact top i) (above i)

#print axioms assemble
#print axioms derivative_system
end ExactCorrection
