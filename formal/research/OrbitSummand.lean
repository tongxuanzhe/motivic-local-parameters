import OrbitNilpotent

/-!
Passing a common orbit to a summand. The two coefficient realizations
may use different bases on the summand. Only the ambient endomorphism
(the projector with its possible Tate scalar) has to be the same.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Polynomial
namespace OrbitFactor
variable {m n K : Type*} [Field K] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

def Central (G : Set (Matrix n n K)) (C : Matrix n n K) : Prop :=
  ∀ g ∈ G, Commute C g

/-- Only the transitivity part of a conjugacy orbit is needed. -/
structure Orbit (G : Set (Matrix n n K)) where
  carrier : Set (Matrix n n K)
  sub : carrier ⊆ G
  conj : ∀ x ∈ carrier, ∀ y ∈ carrier,
    ∃ h : (Matrix n n K)ˣ, h.val ∈ G ∧ h.val * x = y * h.val

variable {G : Set (Matrix n n K)} {O : Orbit G} {C : Matrix n n K}

theorem unit_equal (h : (Matrix n n K)ˣ) {A B : Matrix n n K}
    (e : h.val * A = B * h.val) : A.charpoly = B.charpoly := by
  calc A.charpoly
    _ = (A * (↑(h⁻¹) : Matrix n n K) * h.val).charpoly := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ = (h.val * (A * (↑(h⁻¹) : Matrix n n K))).charpoly := Matrix.charpoly_mul_comm _ _
    _ = B.charpoly := by rw [← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]

theorem Orbit.coefficient (cent : Central G C) {x y : Matrix n n K}
    (hx : x ∈ O.carrier) (hy : y ∈ O.carrier) :
    (C * x).charpoly = (C * y).charpoly := by
  obtain ⟨h, hg, he⟩ := O.conj _ hx _ hy
  apply unit_equal h
  rw [← mul_assoc, (cent _ hg).symm.eq, mul_assoc, he, mul_assoc]

/-- A factorization of the projected action in either basis. No argument
assumes a full set of eigenvectors for the original matrix F. -/
structure Reading (O : Orbit G) (C : Matrix n n K) (Y : Matrix m m K) where
  F : Matrix n n K
  S : Matrix n n K
  mem : F ∈ G
  orbit : S ∈ O.carrier
  commute : Commute F S
  nil : IsNilpotent (F-S)
  A : Matrix m n K
  B : Matrix n m K
  small : A * B = Y
  large : B * A = C * F

/-- Applied to the projection P and inclusion Q of a summand. -/
def readingOfCut (O : Orbit G) (F S : Matrix n n K) (mem : F ∈ G) (orb : S ∈ O.carrier)
    (commute : Commute F S) (nil : IsNilpotent (F-S))
    (P : Matrix m n K) (Q : Matrix n m K) :
    Reading O (Q * P) (P * F * Q) where
  F := F
  S := S
  mem := mem
  orbit := orb
  commute := commute
  nil := nil
  A := P * F
  B := Q
  small := rfl
  large := (Matrix.mul_assoc Q P F).symm

variable [Infinite K]

theorem Reading.ambient (cent : Central G C) {Y : Matrix m m K} (d : Reading O C Y) :
    X ^ Fintype.card n * Y.charpoly = X ^ Fintype.card m * (C*d.S).charpoly := by
  have h := Matrix.charpoly_mul_comm' d.A d.B
  rw [d.small, d.large, insert_equal (cent d.F d.mem)
    (cent d.S (O.sub d.orbit)) d.commute d.nil] at h
  exact h

theorem Reading.compare (cent : Central G C) {Y Z : Matrix m m K}
    (d : Reading O C Y) (e : Reading O C Z) : Y.charpoly = Z.charpoly := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card n) (X_ne_zero (R := K)))
  rw [d.ambient cent, e.ambient cent, Orbit.coefficient cent d.orbit e.orbit]

theorem compare_over_fields {L L' : Type*} [Field L] [Field L']
    (i : L →+* K) (j : L' →+* K) (cent : Central G C)
    {Y : Matrix m m L} {Z : Matrix m m L'}
    (d : Reading O C (Y.map i)) (e : Reading O C (Z.map j)) :
    Y.charpoly.map i = Z.charpoly.map j := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  exact Reading.compare cent d e

#print axioms Orbit.coefficient
#print axioms Reading.compare
#print axioms compare_over_fields
end OrbitFactor
