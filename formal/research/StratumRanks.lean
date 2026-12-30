import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank identities for the two opposite halves of the weight complex. -/
set_option autoImplicit false
open Finset
namespace StratumRanks

def moment (n : ℕ) (z : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, ((i : ℤ) + 1) * z (i + 1)

lemma telescope (p : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, ((i : ℤ) + 1) * (p i - p (i+1))) =
      (∑ i ∈ range n, p i) - (n : ℤ) * p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

/-- Each of the two sides is controlled by ranks in only one layer. -/
theorem two_rows (n : ℕ) (p q F G k l : ℕ → ℤ)
    (e : p n = 0) (e' : q n = 0)
    (a : ∀ i < n, p i - q (i+1) = F (i+1) + k (i+1))
    (b : ∀ i < n, q i - p (i+1) = G (i+1) + l (i+1)) :
    (∑ i ∈ range n, (p i + q i)) =
    (moment n F + moment n k) + (moment n G + moment n l) := by
  have h := telescope (fun i ↦ p i + q i) n
  simp only [e,e',add_zero,mul_zero,sub_zero] at h
  rw [← h]
  unfold moment
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have t : p i + q i - (p (i+1)+q (i+1)) =
      (F (i+1) + k (i+1)) + (G (i+1) + l (i+1)) := by
    linarith only [a i (mem_range.mp hi),b i (mem_range.mp hi)]
  rw [t]
  ring

def alt (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => u i - alt u i

theorem recover (u R P : ℕ → ℤ) (r0 : R 0 = 0) (p0 : P 0 = 0)
    (total : ∀ i, R (i+1) + R i = u i)
    (pair : ∀ i, P (i+1) + P i = R (i+1)) :
    P = alt (fun i ↦ alt u (i+1)) := by
  have r : R = alt u := by
    funext i
    induction i with
    | zero => exact r0
    | succ i ih => rw [alt, ← ih]; linarith only [total i]
  funext i
  induction i with
  | zero => exact p0
  | succ i ih => rw [alt, ← ih, ← r]; linarith only [pair i]

#print axioms telescope
#print axioms two_rows
#print axioms recover
end StratumRanks
