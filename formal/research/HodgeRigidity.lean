import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite majorization. Each row is listed in decreasing order, with an
arbitrary last value repeated after its last index. The total sum of
squares may be supplied as an inequality. No comparison of Hodge
realizations or construction of rotation weights is an input of Lean.
-/
set_option autoImplicit false
open Finset
noncomputable section

namespace HodgeRigidity

def Prefix (x y : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, (y i - x i)

def Gap (x y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range d, (y i ^ 2 - x i ^ 2)

def Cost (x y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range d, (y i - x i) ^ 2

lemma prefix_step (x y : ℕ → ℝ) (k : ℕ) :
    Prefix x y (k+1) = Prefix x y k + (y k - x k) := by
  simp only [Prefix, sum_range_succ]

lemma weighted_prefix (x y : ℕ → ℝ) (d : ℕ)
    (hdec : ∀ i < d, x (i+1) ≤ x i)
    (hpre : ∀ k ≤ d, 0 ≤ Prefix x y k) :
    x d * Prefix x y d ≤ ∑ i ∈ range d, x i * (y i - x i) := by
  induction d with
  | zero => simp [Prefix]
  | succ d ih =>
    have ih' := ih (fun i hi => hdec i (Nat.lt_succ_of_lt hi))
      (fun k hk => hpre k (Nat.le.step hk))
    calc
      _ ≤ x d * Prefix x y (d+1) :=
        mul_le_mul_of_nonneg_right (hdec d (Nat.lt_succ_self _)) (hpre _ le_rfl)
      _ = x d * Prefix x y d + x d * (y d - x d) := by rw [prefix_step, mul_add]
      _ ≤ _ := by rw [sum_range_succ]; exact add_le_add_left ih' _

lemma cost_le_gap (x y : ℕ → ℝ) (d : ℕ)
    (hdec : ∀ i < d, x (i+1) ≤ x i)
    (hpre : ∀ k ≤ d, 0 ≤ Prefix x y k)
    (hend : Prefix x y d = 0) :
    Cost x y d ≤ Gap x y d := by
  have b := weighted_prefix x y d hdec hpre
  rw [hend, mul_zero] at b
  have id : Gap x y d = Cost x y d + 2 * ∑ i ∈ range d, x i * (y i - x i) := by
    rw [Gap, Cost, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

lemma pointwise_cost (x y : ℕ → ℝ) (d k : ℕ) (hk : k < d) :
    (y k - x k) ^ 2 ≤ Cost x y d :=
  single_le_sum (f := fun i => (y i - x i)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hk)

lemma cost_nonneg (x y : ℕ → ℝ) (d : ℕ) : 0 ≤ Cost x y d :=
  sum_nonneg fun _ _ => sq_nonneg _

variable {ι : Type*} {s : Finset ι} {n : ι → ℕ} {X Y : ι → ℕ → ℝ}

theorem simultaneous
    (hd : ∀ j ∈ s, ∀ i < n j, X j (i+1) ≤ X j i)
    (hp : ∀ j ∈ s, ∀ k ≤ n j, 0 ≤ Prefix (X j) (Y j) k)
    (he : ∀ j ∈ s, Prefix (X j) (Y j) (n j) = 0)
    (budget : ∑ j ∈ s, Gap (X j) (Y j) (n j) ≤ 0) :
    ∀ j ∈ s, ∀ k < n j, X j k = Y j k := by
  intro j hj k hk
  have top : (Y j k - X j k)^2 ≤ 0 := calc
    _ ≤ Cost (X j) (Y j) (n j) := pointwise_cost _ _ _ _ hk
    _ ≤ ∑ i ∈ s, Cost (X i) (Y i) (n i) :=
      single_le_sum (f := fun i => Cost (X i) (Y i) (n i))
        (fun i _ => cost_nonneg _ _ _) hj
    _ ≤ ∑ i ∈ s, Gap (X i) (Y i) (n i) :=
      sum_le_sum fun i hi => cost_le_gap _ _ _ (hd i hi) (hp i hi) (he i hi)
    _ ≤ 0 := budget
  nlinarith [sq_nonneg (Y j k - X j k)]

/-- A positive probability known to be an integer equals one. -/
theorem positive_integral_mass (x : ℝ) (p : 0 < x) (u : x ≤ 1)
    (hz : ∃ z : ℤ, x = z) : x = 1 := by
  obtain ⟨z, rfl⟩ := hz
  have a : (0:ℤ) < z := by exact_mod_cast p
  have b : z ≤ (1:ℤ) := by exact_mod_cast u
  have e : z = 1 := le_antisymm b (Int.add_one_le_of_lt a)
  rw [e, Int.cast_one]

/-- A one-step error bound useful even with an inexact upper budget. -/
theorem row_error
    (hd : ∀ j ∈ s, ∀ i < n j, X j (i+1) ≤ X j i)
    (hp : ∀ j ∈ s, ∀ k ≤ n j, 0 ≤ Prefix (X j) (Y j) k)
    (he : ∀ j ∈ s, Prefix (X j) (Y j) (n j) = 0)
    {ε : ℝ} (budget : ∑ j ∈ s, Gap (X j) (Y j) (n j) ≤ ε) :
    ∀ j ∈ s, ∀ k < n j, (Y j k - X j k)^2 ≤ ε := by
  intro j hj k hk
  exact (pointwise_cost (X j) (Y j) (n j) k hk).trans <|
    (single_le_sum (f := fun i => Cost (X i) (Y i) (n i))
      (fun i _ => cost_nonneg _ _ _) hj).trans <|
    (sum_le_sum fun i hi => cost_le_gap _ _ _ (hd i hi) (hp i hi) (he i hi)).trans budget

end HodgeRigidity
