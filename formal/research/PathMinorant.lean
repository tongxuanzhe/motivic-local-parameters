import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integer weights and the finite positive certificate used with
    Schur characters. No representation theory is assumed in these identities. -/
namespace PathMinorant
open Finset
def quartic (n x : ℤ) := x * (n - x) * (n^2 + x * (n - x))

def weight (n x : ℤ) := if 0 ≤ x ∧ x ≤ n then quartic n x else 0

theorem center (n x : ℤ) :
    n^2 * (quartic n (x-1) + quartic n (x+1) - 2 * quartic n x)
      + 12 * quartic n x = 2*n^2 + 12*(x*(n-x))^2 := by
  unfold quartic
  ring

theorem nonneg (n x : ℤ) : 0 ≤ weight n x := by
  unfold weight
  split
  · rename_i h
    have p := h.1
    have q := sub_nonneg.mpr h.2
    unfold quartic
    positivity
  · exact le_rfl

theorem step (n x : ℤ) :
    2*n^2 * weight n x ≤ n^2 * (weight n (x-1) + weight n (x+1))
      + 12 * weight n x := by
  by_cases h : 0 < x ∧ x < n
  · unfold weight
    simp only [show 0 ≤ x ∧ x ≤ n by omega, show 0 ≤ x-1 ∧ x-1 ≤ n by omega,
      show 0 ≤ x+1 ∧ x+1 ≤ n by omega, and_self, ite_true]
    linarith only [center n x, sq_nonneg n, sq_nonneg (x*(n-x))]
  · have z : weight n x = 0 := by
      unfold weight
      split
      · have hx : x = 0 ∨ x = n := by omega
        rcases hx with hx | hx <;> simp [hx, quartic]
      · rfl
    rw [z, mul_zero, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (nonneg ..) (nonneg ..))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (n : ℤ) (v : ι → ℤ) := ∏ i, weight n (v i)

omit [DecidableEq ι] in
theorem box_nonneg (n : ℤ) (v : ι → ℤ) : 0 ≤ box n v :=
  prod_nonneg fun _ _ => nonneg ..

theorem change_one (n : ℤ) (v : ι → ℤ) (i : ι) (u : ℤ) :
    box n (Function.update v i u) =
        weight n u * ∏ j ∈ univ.erase i, weight n (v j) := by
  unfold box
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def nbr (n : ℤ) (v : ι → ℤ) (i : ι) :=
    box n (Function.update v i (v i - 1)) + box n (Function.update v i (v i + 1))

theorem direction (n : ℤ) (v : ι → ℤ) (i : ι) :
    2*n^2 * box n v ≤ n^2 * nbr n v i + 12 * box n v := by
  unfold nbr
  rw [change_one, change_one]
  have h := mul_le_mul_of_nonneg_right (step n (v i))
     (show 0 ≤ ∏ j ∈ univ.erase i, weight n (v j) from prod_nonneg fun _ _ => nonneg ..)
  unfold box
  rw [← mul_prod_erase univ (fun j => weight n (v j)) (mem_univ i)]
  linarith only [h]

def coeff (n : ℤ) (v : ι → ℤ) :=
    n^2 * ∑ i, nbr n v i + (24 - 2*n^2)*(Fintype.card ι : ℤ)*box n v

theorem coeff_lower (n : ℤ) (v : ι → ℤ) :
    12*(Fintype.card ι : ℤ)*box n v ≤ coeff n v := by
  have h := sum_le_sum (s := univ) (fun i _ => direction n v i)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at h
  unfold coeff
  linarith only [h]

theorem coeff_nonneg (n : ℤ) (v : ι → ℤ) : 0 ≤ coeff n v :=
  (mul_nonneg (by positivity) (box_nonneg n v)).trans (coeff_lower ..)

theorem outside {n d t ε s : ℝ} (h : 24*d ≤ n^2 * ε^2) (l : ε^2 ≤ t) :
    (24*d-n^2*t)*s^2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h.trans (mul_le_mul_of_nonneg_left l (sq_nonneg _)))) (sq_nonneg _)

theorem inside {n d t s S : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (l : s^2 ≤ S^2) :
    (24*d-n^2*t)*s^2 ≤ 24*d*S^2 := by
  exact mul_le_mul (sub_le_self _ (mul_nonneg (sq_nonneg n) ht)) l
    (sq_nonneg _) (by positivity)

theorem lower {J : Type*} (s : Finset J) (B a : J → ℝ) (d W m : ℝ)
    (hp : 0 ≤ d) (hw : 0 ≤ W) (ha : ∑ i ∈ s, a i ^ 2 ≤ W)
    (hm : 12*d*(∑ i ∈ s, B i ^ 2) ≤ m) :
    24*d*(∑ i ∈ s, B i * a i)^2 ≤ 2*W*m := by
  have hh := (sum_mul_sq_le_sq_mul_sq s B a).trans
    (mul_le_mul_of_nonneg_left ha (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ 24*d*((∑ i ∈ s, B i ^ 2) * W) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 2*W*(12*d*(∑ i ∈ s, B i ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end PathMinorant
