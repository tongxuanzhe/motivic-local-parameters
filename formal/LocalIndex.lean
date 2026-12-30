import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
The determinant obstruction in (13642) and (13660).
The matrix B followed by the coefficient automorphism s is the semilinear
map x -> B s(x).  The conclusions below use only the explicitly listed
valuation data, not an assumption about the predicted minimal multiplicity.
-/
set_option autoImplicit false

namespace LocalIndex

open Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

def iterateMatrix (s : K ≃+* K) (B : Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | n + 1 => B * s.mapMatrix (iterateMatrix s B n)

structure InvariantOrder (s : K ≃+* K) where
  v : K → ℤ
  one : v 1 = 0
  mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  fixed : ∀ x, v (s x) = v x

variable {s : K ≃+* K} (u : InvariantOrder s)

theorem iterate_det_order (B : Matrix ι ι K) (hB : B.det ≠ 0) (n : ℕ) :
    (iterateMatrix s B n).det ≠ 0 ∧
      u.v (iterateMatrix s B n).det = (n : ℤ) * u.v B.det := by
  induction n with
  | zero => simp [iterateMatrix, u.one]
  | succ n ih =>
    have hs : s (iterateMatrix s B n).det ≠ 0 := by
      intro h
      exact ih.1 (s.injective (h.trans (map_zero s).symm))
    rw [iterateMatrix, Matrix.det_mul, ← RingEquiv.map_det]
    refine ⟨mul_ne_zero hB hs, ?_⟩
    rw [u.mul hB hs, u.fixed, ih.2, Nat.cast_succ]
    ring

theorem power_order {x : K} (hx : x ≠ 0) (r : ℕ) :
    u.v (x ^ r) = (r : ℤ) * u.v x := by
  induction r with
  | zero => rw [pow_zero, u.one, Nat.cast_zero, zero_mul]
  | succ r ih =>
    rw [pow_succ, u.mul (pow_ne_zero r hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem scalar_wrap (B : Matrix ι ι K) (hB : B.det ≠ 0) {x : K} (hx : x ≠ 0)
    {n : ℕ} (eqn : iterateMatrix s B n = x • (1 : Matrix ι ι K)) :
    (n : ℤ) * u.v B.det = (Fintype.card ι : ℤ) * u.v x := by
  rw [← (iterate_det_order u B hB n).2, eqn, Matrix.det_smul, Matrix.det_one, mul_one,
      power_order u hx]

theorem valuation_one (B : Matrix ι ι K) (hB : B.det ≠ 0) {x : K} (hx : x ≠ 0)
    (unitSlope : u.v x = 1) {n : ℕ}
    (eqn : iterateMatrix s B n = x • (1 : Matrix ι ι K)) :
    n ∣ Fintype.card ι := by
  have h := scalar_wrap u B hB hx eqn
  rw [unitSlope, mul_one] at h
  exact Int.natCast_dvd_natCast.mp ⟨u.v B.det, h.symm⟩

theorem remove_gcd {d r f : ℕ} (hd : 0 < d) (h : d ∣ r * f) :
    d / Nat.gcd d f ∣ r := by
  have pos : 0 < Nat.gcd d f := Nat.gcd_pos_of_pos_left f hd
  apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd pos)
  apply Nat.dvd_of_mul_dvd_mul_right pos
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  exact h

/-- d is the degree of the residual coefficient orbit, h the fibre size,
t the length of a Frobenius orbit over the base, f the residue degree.
The geometric hypothesis is the determinant valuation after t steps. -/
theorem restriction (B : Matrix ι ι K) (hB : B.det ≠ 0)
    {r h d t f c : ℕ} (hh : 0 < h) (hd : 0 < d) (ht : 0 < t)
    (dim : Fintype.card ι = r * h) (prim : Nat.Coprime d c)
    (slope : ((h * d : ℕ) : ℤ) * u.v (iterateMatrix s B t).det =
        (Fintype.card ι : ℤ) * f * t * c) :
    d / Nat.gcd d f ∣ r := by
  rw [(iterate_det_order u B hB t).2, dim, Nat.cast_mul, Nat.cast_mul] at slope
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have fact : (d : ℤ) * u.v B.det = (r : ℤ) * f * c := by
    apply mul_left_cancel₀ (mul_ne_zero hh' ht')
    calc
      _ = (h : ℤ) * d * (t * u.v B.det) := by ring
      _ = (r : ℤ) * h * f * t * c := slope
      _ = _ := by ring
  apply remove_gcd hd
  apply prim.dvd_of_dvd_mul_right
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul, Nat.cast_mul]
  exact ⟨u.v B.det, fact.symm⟩

end LocalIndex
