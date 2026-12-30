import PrimitiveRanks
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open Finset
namespace Pencil

variable {R : Type*} [CommRing R]

def block (t : R) (n : ℕ) := ∑ i ∈ range n, t ^ i

/-- Simultaneously cancels the two copies of every ambient primitive part. -/
theorem two_blocks (t : R) (a b : ℕ) :
    block t (a+1) * block t (b+1) - t * block t a * block t b =
    block t (a+b+1) := by
  have f : block t (a+1) = t^a + block t a := geom_sum_succ'
  have g : block t (b+1) = t*block t b + 1 := geom_sum_succ
  have j : block t (a+b+1) = block t a + t^a * block t (b+1) := by
    unfold block
    rw [Nat.add_assoc,sum_range_add,Finset.mul_sum]
    simp only [pow_add]
  rw [f,j,g]
  ring

/-- The unsigned multiplicity remaining after an alternating binomial sum. -/
theorem exterior_count (s d : ℕ) :
    (∑ j ∈ range (d + 1), (-1 : ℤ)^j * ((s+1).choose (j+1) : ℤ)) =
      1 + (-1 : ℤ)^d * (s.choose (d+1) : ℤ) := by
  induction d with
  | zero =>
    simp [Nat.choose_succ_succ]
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add,pow_succ]
    ring

variable {ι : Type*} [DecidableEq ι]

/-- Fixed horizontal rays sum to one for every permutation cycle profile. -/
theorem on_base_locus (s : Finset ι) (x : ι → R) :
    (∑ a ∈ s.powerset, (∏ j ∈ a, x j) * ∏ j ∈ s \ a, (1 - x j)) = 1 := by
  rw [← prod_add x (fun i ↦ 1 - x i) s]
  simp

theorem signed (s : Finset ι) (x : ι → R) :
    (∑ a ∈ s.powerset, (-1 : R)^a.card * ∏ j ∈ a, x j) =
      ∏ j ∈ s, (1 - x j) := by
  rw [prod_sub (fun _ ↦ (1:R)) x s]
  simp

theorem off_base_locus (s : Finset ι) (h : s.Nonempty) (x : ι → R) :
    (∑ a ∈ s.powerset, (-1 : R)^a.card * ((∏ j ∈ a, x j) - 1)) =
      ∏ j ∈ s, (1 - x j) := by
  have j : (∑ a ∈ s.powerset, (-1 : R)^a.card) = 0 := by
    simpa [zero_pow (Finset.card_pos.mpr h).ne'] using signed s (fun _ ↦ (1 : R))
  simp only [mul_sub,mul_one,sum_sub_distrib, j, sub_zero, signed]

#print axioms two_blocks
#print axioms exterior_count
#print axioms on_base_locus
#print axioms signed
#print axioms off_base_locus
end Pencil
