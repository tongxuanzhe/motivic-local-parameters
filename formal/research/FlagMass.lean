import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Coefficients of m times the product of (m-j) + j z for j from 1 to k. -/
set_option autoImplicit false
noncomputable section
namespace DworkFlag
open Finset

def mass (m : ℚ) : ℕ → ℕ → ℚ
| 0, i => if i = 0 then m else 0
| k+1, 0 => (m - (k+1 : ℚ)) * mass m k 0
| k+1, i+1 => (m - (k+1 : ℚ)) * mass m k (i+1) + (k+1 : ℚ) * mass m k i

theorem above (m : ℚ) (k i : ℕ) (hi : k < i) : mass m k i = 0 := by
  induction k generalizing i with
  | zero => simp [mass, hi.ne']
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [mass,ih (i+1) (by omega),ih i (by omega)]
      ring

def avg (m : ℚ) (k : ℕ) (f : ℚ → ℚ) :=
  ∑ i ∈ range (k+1), mass m k i * f i

@[simp] theorem avg_zero (m : ℚ) (f : ℚ → ℚ) :
    avg m 0 f = m * f 0 := by simp [avg,mass]

theorem avg_step (m : ℚ) (k : ℕ) (f : ℚ → ℚ) :
    avg m (k+1) f =
    avg m k (fun x => (m-(k+1:ℚ))*f x + (k+1:ℚ)*f (x+1)) := by
  unfold avg
  have z : ∀ i : ℕ, mass m (k+1) (i+1) * f (↑(i+1:ℕ)) =
      (m-(k+1:ℚ))*mass m k (i+1)*f (↑(i+1:ℕ)) +
      (k+1:ℚ)*mass m k i * f ((i:ℚ)+1) := by
    intro i
    rw [mass,Nat.cast_add,Nat.cast_one]
    ring
  have t := sum_range_succ' (fun i : ℕ => (m-(k+1:ℚ))*mass m k i * f i) (k+1)
  rw [sum_range_succ,above m k (k+1) (by omega),mul_zero,zero_mul,add_zero,
       Nat.cast_zero] at t
  rw [sum_range_succ']
  simp_rw [z]
  rw [sum_add_distrib, show mass m (k+1) 0 = (m-(k+1:ℚ))*mass m k 0 by rw [mass], Nat.cast_zero,add_right_comm,← t,
      ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem total (m : ℚ) (k : ℕ) :
    (∑ i ∈ range (k+1), mass m k i) = m^(k+1) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have h := avg_step m k (fun _ => 1)
    have h1 : m - (k+1:ℚ) + (k+1:ℚ) = m := by ring
    simp only [avg,mul_one,h1,← sum_mul,ih] at h
    rw [h,pow_succ m (k+1)]

end DworkFlag
#print axioms DworkFlag.above
#print axioms DworkFlag.avg_step
#print axioms DworkFlag.total
