import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

/-!
The multiplicity step in (13557)–(13559). I indexes pairs of a phase
and a monodromy length, P the global irreducible characters, and R the
local ones. The two rank assumptions distinguish the ambient space from
the part detected by the test representations.
-/
set_option autoImplicit false
open Finset
namespace RegularRestriction

variable {I P R : Type*} [Fintype I] [Fintype P] [Fintype R]

def rank (w : I → ℕ) (d : R → ℕ) (x : I → R → ℕ) :=
  ∑ i, w i * ∑ r, d r * x i r

def homDim (res : P → R → ℕ) (x : I → R → ℕ) (i : I) (p : P) :=
  ∑ r, res p r * x i r

theorem total (w : I → ℕ) (d : R → ℕ) (D : P → ℕ)
    (res : P → R → ℕ) (c : ℕ)
    (reg : ∀ r, ∑ p, D p * res p r = c * d r) (x : I → R → ℕ) :
    (∑ i, w i * ∑ p, D p * homDim res x i p) = c * rank w d x := by
  unfold rank homDim
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm c (w i)]
  congr 1
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_mul, reg]

theorem weighted_tight {A : Type*} [Fintype A] (w x y : A → ℕ)
    (pos : ∀ a, 0 < w a) (le : ∀ a, x a ≤ y a)
    (eq : ∑ a, w a * x a = ∑ a, w a * y a) :
    ∀ a, x a = y a := by
  intro a
  apply Nat.eq_of_mul_eq_mul_left (pos a)
  exact (sum_eq_sum_iff_of_le (fun b _ => Nat.mul_le_mul_left (w b) (le b))).1 eq a
    (mem_univ a)

theorem saturation (w : I → ℕ) (d : R → ℕ) (D : P → ℕ)
    (res : P → R → ℕ) {c n : ℕ} (hc : 0 < c)
    (reg : ∀ r, ∑ p, D p * res p r = c * d r)
    (hw : ∀ i, 0 < w i) (hD : ∀ p, 0 < D p)
    (actual angle : I → R → ℕ) (full : rank w d actual = n)
    (cap : rank w d angle ≤ n)
    (transport : ∀ i p, homDim res actual i p ≤ homDim res angle i p) :
    rank w d angle = n ∧ ∀ i p, homDim res actual i p = homDim res angle i p := by
  let f (x : I → R → ℕ) (i : I) := ∑ p, D p * homDim res x i p
  have le (i : I) : f actual i ≤ f angle i :=
    sum_le_sum fun p _ => Nat.mul_le_mul_left _ (transport i p)
  have ge : n ≤ rank w d angle := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [← full, ← total w d D res c reg, ← total w d D res c reg]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le i)
  have eq := Nat.le_antisymm cap ge
  have tight := weighted_tight w (f actual) (f angle) hw le (by
    unfold f
    rw [total w d D res c reg, total w d D res c reg, full, eq])
  exact ⟨eq, fun i => weighted_tight D _ _ hD (transport i) (tight i)⟩

end RegularRestriction
