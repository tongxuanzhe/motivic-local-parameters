import OrbitSummand
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts

/-!
Descent without a rational representative of a semisimple orbit.
A point x may live over an infinite Galois extension A/E (in particular
an algebraic closure in characteristic zero).  Conjugacy is tested only
after a change of fields i : A → K.  We descend the polynomial of the
small operator even if the only matrix known over E is the large C.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix Polynomial
namespace OrbitFactor
variable {m n E A K : Type*} [Field E] [Field A] [Field K]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Algebra E A] [IsGalois E A]

theorem poly_descent (i : A →+* K) (p : A[X])
    (stable : ∀ σ : Gal(A/E), p.map (i.comp σ.toRingHom) = p.map i) :
    ∃! q : E[X], q.map (algebraMap E A) = p := by
  have exists_q : p ∈ lifts (algebraMap E A) := by
    rw [lifts_iff_coeff_lifts]
    intro d
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    apply i.injective
    have he := congrArg (fun t : K[X] => t.coeff d) (stable σ)
    simp only [coeff_map, RingHom.comp_apply] at he
    exact he
  obtain ⟨q, hq⟩ := (lifts_iff_set_range _).mp exists_q
  exact ⟨q, hq, fun t ht => Polynomial.map_injective (algebraMap E A)
    (algebraMap E A).injective (ht.trans hq.symm)⟩

/-- Removing any extra zero roots preserves the field of coefficients. -/
theorem strip_powers (f : E →+* K) {p : E[X]} {q : K[X]} {a b : ℕ}
    (h : X^a * q = X^b * p.map f) :
    ∃! t : E[X], t.map f = q := by
  have lifted : q ∈ lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro d
    refine ⟨(X^b * p).coeff (d+a), ?_⟩
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X, ← h, coeff_X_pow_mul]
  obtain ⟨t, ht⟩ := (lifts_iff_set_range _).mp lifted
  exact ⟨t, ht, fun s hs => Polynomial.map_injective f f.injective (hs.trans ht.symm)⟩

variable {G : Set (Matrix n n K)} {O : Orbit G}
  (i : A →+* K) (C : Matrix n n E) (x : Matrix n n A)

def RationalPointData (O : Orbit G) (i : A →+* K) (x : Matrix n n A) : Prop :=
  ∀ σ : Gal(A/E), x.map (i.comp σ.toRingHom) ∈ O.carrier

omit [DecidableEq n] [IsGalois E A] in
theorem mul_after_aut (σ : Gal(A/E)) :
    ((C.map (algebraMap E A)) * x).map (i.comp σ.toRingHom) =
      C.map (i.comp (algebraMap E A)) * x.map (i.comp σ.toRingHom) := by
  rw [Matrix.map_mul]
  congr 1
  ext a b
  change i (σ (algebraMap E A (C a b))) = i (algebraMap E A (C a b))
  rw [σ.commutes]

theorem orbit_descent
    (cent : Central G (C.map (i.comp (algebraMap E A))))
    (hx : RationalPointData (E := E) O i x) :
    ∃! p : E[X], p.map (algebraMap E A) = (C.map (algebraMap E A) * x).charpoly := by
  apply poly_descent i
  intro σ
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, mul_after_aut]
  have h : (C.map (algebraMap E A) * x).map i =
      C.map (i.comp (algebraMap E A)) * x.map i := Matrix.map_mul
  rw [h]
  exact Orbit.coefficient cent (hx σ) (hx (AlgEquiv.refl))

variable [Infinite K]

theorem reading_descent
    (cent : Central G (C.map (i.comp (algebraMap E A))))
    (hx : RationalPointData (E := E) O i x)
    {Y : Matrix m m K}
    (d : Reading O (C.map (i.comp (algebraMap E A))) Y) :
    ∃! p : E[X], p.map (i.comp (algebraMap E A)) = Y.charpoly := by
  obtain ⟨p, hp, _⟩ := orbit_descent i C x cent hx
  apply strip_powers (i.comp (algebraMap E A)) (p := p)
    (a := Fintype.card n) (b := Fintype.card m)
  rw [d.ambient cent, ← Polynomial.map_map, hp, ← Matrix.charpoly_map, Matrix.map_mul]
  exact congrArg _ (Orbit.coefficient cent d.orbit (hx (AlgEquiv.refl)))

#print axioms poly_descent
#print axioms strip_powers
#print axioms orbit_descent
#print axioms reading_descent
end OrbitFactor
