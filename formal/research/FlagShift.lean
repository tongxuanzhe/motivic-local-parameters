import FlagWeight
import Mathlib.Tactic.Positivity

/-! Shift all three sums, including both ends. Here m = h + 5. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DworkFlag
open Finset

theorem shift1 (h : ℕ) (P : ℕ → ℚ) :
    (∑ j ∈ range (h+5), P j * weight (h+5) ((j:ℚ)-1)) =
    ∑ j ∈ range (h+1), P (j+1) * weight (h+5) j := by
  rw [sum_range_succ', sum_range_succ, sum_range_succ, sum_range_succ]
  have e (j : ℕ) : ((↑(j+1) : ℚ) - 1) = j := by
    push_cast
    ring
  simp_rw [e]
  simp only [weight,Nat.cast_succ,Nat.cast_zero]
  ring

theorem shift2 (h : ℕ) (P : ℕ → ℚ) :
    (∑ j ∈ range (h+5), P j * weight (h+5) ((j:ℚ)-2)) =
    ∑ j ∈ range (h+1), P (j+2) * weight (h+5) j := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ, sum_range_succ]
  have e (j : ℕ) : ((↑(j+2) : ℚ) - 2) = j := by
    push_cast
    ring
  simp_rw [e]
  simp only [weight,Nat.cast_succ,Nat.cast_zero]
  ring

theorem shift3 (h : ℕ) (P : ℕ → ℚ) :
    (∑ j ∈ range (h+5), P j * weight (h+5) ((j:ℚ)-3)) =
    ∑ j ∈ range (h+1), P (j+3) * weight (h+5) j := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ]
  have e (j : ℕ) : ((↑(j+3) : ℚ) - 3) = j := by
    push_cast
    ring
  simp_rw [e]
  simp only [weight,Nat.cast_succ,Nat.cast_zero]
  ring

def gap (h : ℕ) (P : ℕ → ℚ) :=
  ∑ j ∈ range (h+1), weight (h+5) j * (P (j+1)-2*P (j+2)+P (j+3))

theorem shift_all (h : ℕ) (P : ℕ → ℚ) :
    (∑ j ∈ range (h+5), P j * Q (h+5) j) = gap h P := by
  unfold Q gap
  simp_rw [mul_add,mul_sub,show ∀ (p w : ℚ), p*(2*w)=2*(p*w) by intros; ring]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,shift1,shift2,shift3,
      mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem first_coefficient (h : ℕ) :
    let m := (h:ℚ)+5
    gap h (mass m (h+4)) = -(m^(h+2))*factored m/8 := by
  let m := (h:ℚ)+5
  have hm : m = ↑(h+4:ℕ)+1 := by
    dsimp [m]
    push_cast
    ring
  have eq := coefficient m (h+4) hm
  have t : avg m (h+4) (Q m) = gap h (mass m (h+4)) :=
    shift_all h (mass m (h+4))
  rw [t] at eq
  change gap h (mass m (h+4)) = -(m^(h+2))*factored m/8
  have hp : 0 < m := by dsimp [m]; positivity
  apply mul_left_cancel₀ (show m^4 ≠ 0 by positivity)
  rw [eq]
  ring

theorem first_negative (h : ℕ) :
    gap h (mass ((h:ℚ)+5) (h+4)) < 0 := by
  rw [first_coefficient]
  have h0 : (0:ℚ) ≤ h := by positivity
  let m := (h:ℚ)+5
  have h1 : 0 < m-1 := by dsimp [m]; linarith
  have h2 : 0 < m-2 := by dsimp [m]; linarith
  have h3 : 0 < m-3 := by dsimp [m]; linarith
  have h4 : 0 < m-4 := by dsimp [m]; linarith
  have hp : 0 < m := by dsimp [m]; positivity
  have a : 0 < m^(h+2)*factored m/8 := by unfold factored; positivity
  change -(m^(h+2))*factored m/8 < 0
  rw [neg_mul,neg_div]
  exact neg_neg_of_pos a

end DworkFlag
#print axioms DworkFlag.shift_all
#print axioms DworkFlag.first_coefficient
#print axioms DworkFlag.first_negative
