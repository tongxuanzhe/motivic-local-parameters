import HarmonicPolynomial
import Mathlib.LinearAlgebra.Trace
set_option autoImplicit false
noncomputable section
namespace Harmonic
open Module LinearMap Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A projector representing cycles modulo boundaries. -/
structure Represents (E : Module.End K V) (Z B : Submodule K V) : Prop where
  toCycles : ∀ x, E x ∈ Z
  killsB : ∀ x ∈ B, E x = 0
  fixes : ∀ x, E (E x) = E x
  identityMod : ∀ x ∈ Z, E x - x ∈ B

variable {D E : Module.End K V} {Z B : Submodule K V}

omit [FiniteDimensional K V] in
lemma Represents.idempotent (h : Represents E Z B) : E * E = E :=
  LinearMap.ext fun x => h.fixes x

omit [FiniteDimensional K V] in
lemma Represents.unique (h : Represents E Z B) (x y : V) (hx : E x = x)
    (hy : E y = y) (he : x-y ∈ B) : x = y := by
  have := h.killsB _ he
  rwa [map_sub, hx, hy, sub_eq_zero] at this

/-- Works uniformly for every realization with the given characteristic polynomial. -/
theorem represents_eval {b : ℕ} {q : K[X]} (dim : finrank K Z = finrank K B + b)
    (hBZ : B ≤ Z) (hD : Z.map D ≤ B) (test : D.charpoly.coeff b ≠ 0)
    (unit : q.coeff 0 = 1)
    (form : X ^ b * q = C (D.charpoly.coeff b)⁻¹ * D.charpoly) :
    Represents (aeval D q) Z B := by
  obtain ⟨surj, into, nil, _, _⟩ := detect D Z B dim hD test
  obtain ⟨l,r⟩ := kills D form nil
  obtain ⟨U, hu, _, st⟩ := diff D unit
  constructor
  · intro x
    apply into
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun l x)
  · intro x hx
    rw [← surj] at hx
    obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
    exact DFunLike.congr_fun r y
  · intro x
    have he := DFunLike.congr_fun hu (aeval D q x)
    have hz : D (aeval D q x) = 0 := DFunLike.congr_fun l x
    rwa [LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply,hz,map_zero,sub_eq_zero] at he
  · intro x hx
    have he := DFunLike.congr_fun hu x
    rw [LinearMap.sub_apply,Module.End.one_apply,Module.End.mul_apply] at he
    rw [he]
    exact st B (fun z hz ↦ hD (Submodule.mem_map.mpr ⟨z,hBZ hz,rfl⟩))
      _ (hD (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))

theorem simultaneous {p : K[X]} {b : ℕ} (order : p.natTrailingDegree = b)
    (ne : p.coeff b ≠ 0) :
    ∃ q : K[X], q.coeff 0 = 1 ∧ ∀ (D : Module.End K V) (Z B : Submodule K V),
      D.charpoly = p → finrank K Z = finrank K B + b → B ≤ Z →
      Z.map D ≤ B → Represents (aeval D q) Z B := by
  obtain ⟨q,hq,form⟩ := normalize order ne
  refine ⟨q,hq,fun D Z B hp dim hBZ hD ↦ ?_⟩
  apply represents_eval dim hBZ hD _ hq
  · exact hp.symm ▸ form
  · exact hp.symm ▸ ne

#print axioms Represents.idempotent
#print axioms Represents.unique
#print axioms represents_eval
#print axioms simultaneous
end Harmonic
