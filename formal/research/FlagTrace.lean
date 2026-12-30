import FlagBracket
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The trace of the cubic raising operator on the second diagonal commutator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace DworkFlag
open Finset Matrix
variable {K : Type*} [CommRing K]

def shift (d a : ℕ) (w : ℕ → K) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j i => if j.val = i.val+a then w i.val else 0

theorem shift_mul (d a b : ℕ) (r s : ℕ → K) :
    shift d a r * shift d b s =
    shift d (a+b) (fun i => r (i+b)*s i) := by
  ext j i
  rw [Matrix.mul_apply]
  by_cases h : i.val + b < d
  · let t : Fin d := ⟨i.val + b,h⟩
    rw [Finset.sum_eq_single t]
    · have he : j.val = t.val + a ↔ j.val = i.val+(a+b) := by dsimp [t]; omega
      simp only [shift, Matrix.of_apply,he]
      have ht : t.val = i.val + b := rfl
      rw [ite_eq_left ht]
      split <;> simp [ht]
    · intro k _ hn
      have he : k.val ≠ i.val+b := fun a => hn (Fin.ext a)
      simp [shift,he]
    · simp
  · have he : j.val ≠ i.val + (a+b) := by omega
    simp only [shift,Matrix.of_apply,ite_eq_right he]
    apply Finset.sum_eq_zero
    intro k _
    have ht : k.val ≠ i.val+b := by omega
    rw [ite_eq_right ht,mul_zero]

theorem diag_shift (d a : ℕ) (r s : ℕ → K) (i : Fin d) :
    ((shift d a r)ᵀ * shift d a s) i i =
      if i.val+a < d then r i.val*s i.val else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i.val+a < d
  · let t : Fin d := ⟨i.val+a,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single t]
    · simp [shift,t]
    · intro k _ hn
      have he : k.val ≠ i.val+a := fun a => hn (Fin.ext a)
      simp [shift,he]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have ht : k.val ≠ i.val+a := by omega
    simp [shift,ht]

theorem trace_shift3 (h : ℕ) (r s : ℕ → K) :
    trace ((shift (h+4) 3 r)ᵀ * shift (h+4) 3 s) =
      ∑ i ∈ range (h+1), r i*s i := by
  rw [trace]
  simp only [diag_apply, diag_shift]
  change (∑ i : Fin (h+4), (fun i : ℕ => if i+3<h+4 then r i*s i else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i+3<h+4 then r i*s i else 0) (h+4),
      sum_range_succ,sum_range_succ,sum_range_succ]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [add_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [ite_eq_left (by omega)]

def up (h i : ℕ) : K := ((i:K)+1)*((h:K)+3-(i:K))

def wt (h i : ℕ) : K :=
  ((i:K)+1)*(i+2:K)*(i+3:K)*(h+3-i:K)*(h+2-i:K)*(h+1-i:K)

theorem cube_shift (h : ℕ) :
    (((shift (h+4) 1 (up (K:=K) h))ᵀ)^3) =
      (shift (h+4) 3 (wt h))ᵀ := by
  rw [← Matrix.transpose_pow, pow_succ,pow_two,shift_mul,shift_mul]
  congr 2
  funext i
  simp only [up,wt,Nat.cast_succ]
  ring

theorem comm_shift (d : ℕ) (b : ℕ → K) :
    bracket (shift d 1 (fun _ => 1)) (shift d 2 b) =
      shift d 3 (fun i => b i - b (i+1)) := by
  rw [bracket,shift_mul,shift_mul]
  ext i j
  simp only [Matrix.sub_apply,shift,Matrix.of_apply,one_mul,mul_one]
  norm_num
  split <;> ring

theorem detect_trace (h : ℕ) (b : ℕ → K) :
    trace ((((shift (h+4) 1 (up h))ᵀ)^3) *
      bracket (shift (h+4) 1 (fun _ => 1)) (shift (h+4) 2 b)) =
       ∑ i ∈ range (h+1), wt h i*(b i-b (i+1)) := by
  rw [cube_shift,comm_shift,trace_shift3]

end DworkFlag
#print axioms DworkFlag.shift_mul
#print axioms DworkFlag.trace_shift3
#print axioms DworkFlag.detect_trace
