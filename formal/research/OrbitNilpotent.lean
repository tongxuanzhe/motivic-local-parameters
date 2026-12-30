import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The determinant of a commuting nilpotent perturbation.
All matrices here may have repeated eigenvalues. The proof uses no
triangular form and does not require semisimplicity of Frobenius.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Matrix Polynomial
namespace OrbitFactor
variable {m n K : Type*} [Field K] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

theorem det_one_sub {N : Matrix n n K} (hn : IsNilpotent N) :
    (1 - N).det = 1 := by
  have he : N.charpoly = X ^ Fintype.card n :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  have c := congrArg (Polynomial.eval (1:K)) he
  simpa only [eval_charpoly, map_one, eval_pow, eval_X, one_pow] using c

theorem det_unit_sub {A N : Matrix n n K} (ha : IsUnit A)
    (hc : Commute A N) (hn : IsNilpotent N) : (A - N).det = A.det := by
  obtain ⟨U, rfl⟩ := ha
  have hu : Commute (↑(U⁻¹) : Matrix n n K) N := hc.units_inv_left
  have h : (↑U : Matrix n n K) - N = U.val * (1 - (↑(U⁻¹) : Matrix n n K) * N) := by
    rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [h, det_mul, det_one_sub (hu.isNilpotent_mul_left hn), mul_one]

theorem det_equal {A B : Matrix n n K} (hc : Commute A B)
    (hn : IsNilpotent (A-B)) : A.det = B.det := by
  by_cases h : IsUnit A
  · have hk : Commute A (A - B) := (Commute.refl _).sub_right hc
    simpa only [sub_sub_cancel] using (det_unit_sub h hk hn).symm
  by_cases h' : IsUnit B
  · have hk : Commute B (B - A) := (Commute.refl _).sub_right hc.symm
    have hk' : IsNilpotent (B - A) := by rw [← neg_sub]; exact hn.neg
    simpa only [sub_sub_cancel] using det_unit_sub h' hk hk'
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h h'
  exact h.trans h'.symm

theorem charpoly_equal [Infinite K] {A B : Matrix n n K} (hc : Commute A B)
    (hn : IsNilpotent (A-B)) : A.charpoly = B.charpoly := by
  apply Polynomial.funext
  intro x
  have h (T : Matrix n n K) : Commute (Matrix.scalar n x) T :=
    Matrix.scalar_commute x (fun y => mul_comm x y) T
  rw [eval_charpoly, eval_charpoly]
  refine det_equal (((h _).sub_right (h B)).sub_left ((h A).symm.sub_right hc)) ?_
  rw [sub_sub_sub_cancel_left, ← neg_sub]
  exact hn.neg

/-- Any inserted correspondence commuting with both the operator and its
semisimple part. In particular it can include a Tate scalar and a projector. -/
theorem insert_equal [Infinite K] {C F S : Matrix n n K}
    (fc : Commute C F) (sc : Commute C S)
    (fs : Commute F S) (hn : IsNilpotent (F-S)) :
    (C * F).charpoly = (C * S).charpoly := by
  apply charpoly_equal
  · exact ((Commute.refl C).mul_right sc).mul_left (fc.symm.mul_right fs)
  rw [← mul_sub]
  exact (fc.sub_right sc).isNilpotent_mul_left hn

#print axioms charpoly_equal
#print axioms insert_equal
end OrbitFactor
