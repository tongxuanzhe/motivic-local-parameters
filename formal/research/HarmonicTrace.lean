import HarmonicProject
import Mathlib.LinearAlgebra.Trace
set_option autoImplicit false
noncomputable section
namespace Harmonic
open Module LinearMap Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable {Z B : Submodule K V} {E : Module.End K V}

omit [FiniteDimensional K V] in
lemma Represents.respects (h : Represents E Z B) {T : Module.End K V}
    (hT : ∀ y ∈ B, T y ∈ B) {x : V} (hx : x ∈ Z) :
    E (T (E x)) = E (T x) := by
  have he := h.killsB _ (hT _ (h.identityMod _ hx))
  rwa [map_sub,map_sub,sub_eq_zero] at he

omit [FiniteDimensional K V] in
lemma Represents.projector (h : Represents E Z B) (x : E.range) : E x = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  exact h.fixes y

def induced (E T : Module.End K V) : Module.End K E.range :=
  (E.rangeRestrict.comp T).comp E.range.subtype

/-- Cyclic invariance computes the trace on representatives by a single word. -/
theorem trace_formula (E T : Module.End K V) :
    LinearMap.trace K E.range (induced E T) = LinearMap.trace K V (E * T) := by
  unfold induced
  rw [LinearMap.trace_comp_comm']
  rfl

omit [FiniteDimensional K V] in
theorem Represents.composition (h : Represents E Z B)
    {T : Module.End K V} (hT : ∀ y ∈ B, T y ∈ B)
    {S : Module.End K V} (hS : ∀ x ∈ Z, S x ∈ Z) :
    induced E (T * S) = induced E T * induced E S := by
  ext x
  change E (T (S x)) = E (T (E (S x)))
  exact (h.respects hT (hS _ (by rw [← h.projector x]; exact h.toCycles _))).symm

theorem Represents.trace_powers (h : Represents E Z B) {T : Module.End K V}
    (hT : ∀ x ∈ Z, T x ∈ Z) (hB : ∀ y ∈ B, T y ∈ B) (n : ℕ) :
    LinearMap.trace K E.range (induced E T ^ n) =
    LinearMap.trace K V (E * T ^ n) := by
  have p : ∀ m : ℕ, ∀ x ∈ Z, (T ^ m) x ∈ Z := by
    intro m x hx
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact hT _ ih
  have a : induced E T ^ n = induced E (T ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      apply LinearMap.ext
      intro x
      exact Subtype.ext (h.projector x).symm
    | succ m ih =>
      rw [pow_succ',pow_succ',ih, h.composition hB (p m)]
  rw [a,trace_formula]

#print axioms Represents.respects
#print axioms trace_formula
#print axioms Represents.composition
#print axioms Represents.trace_powers
end Harmonic
