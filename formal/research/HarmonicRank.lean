import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Harmonic
open Module LinearMap Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable (D : Module.End K V) (Z B : Submodule K V)

/-- Rank-nullity on cycles, without a stability hypothesis on all of V. -/
lemma rank_on_cycles :
    finrank K (Z.map D) + finrank K (D.ker ⊓ Z : Submodule K V) = finrank K Z := by
  have h := (D.comp Z.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype,
      ← Submodule.finrank_map_subtype_eq Z (D.comp Z.subtype).ker,
      LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype] at h
  rw [inf_comm] at h
  exact h

omit [FiniteDimensional K V] in
lemma ker_le_nil : D.ker ≤ D.maxGenEigenspace 0 := by
  intro x hx
  apply (D.mem_maxGenEigenspace 0 x).2
  exact ⟨1, by simpa using LinearMap.mem_ker.mp hx⟩

lemma zeros_at_least (hD : Z.map D ≤ B) :
    finrank K Z ≤ finrank K B + D.charpoly.natTrailingDegree := by
  have h := rank_on_cycles D Z
  have h₁ := Submodule.finrank_mono hD
  have h₂ := Submodule.finrank_mono
    (le_trans (inf_le_left : D.ker ⊓ Z ≤ D.ker) (ker_le_nil D))
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq] at h₂
  omega

/-- A single nonvanishing coefficient forces both equalities. -/
theorem detect {b : ℕ} (dim : finrank K Z = finrank K B + b)
    (hD : Z.map D ≤ B) (test : D.charpoly.coeff b ≠ 0) :
    (Z.map D = B) ∧ (D.ker ≤ Z) ∧
    (D.maxGenEigenspace 0 = D.ker) ∧ finrank K D.ker = b ∧
    D.charpoly.natTrailingDegree = b := by
  have h := rank_on_cycles D Z
  have h₁ := Submodule.finrank_mono hD
  have h₂ := Submodule.finrank_mono (inf_le_left : D.ker ⊓ Z ≤ D.ker)
  have h₃ := Submodule.finrank_mono (ker_le_nil D)
  have h₄ := LinearMap.finrank_maxGenEigenspace_zero_eq D
  have h₅ := Polynomial.natTrailingDegree_le_of_ne_zero test
  have hi : D.ker ⊓ Z = D.ker :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact ⟨Submodule.eq_of_le_of_finrank_eq hD (by omega),
    inf_eq_left.mp hi, (Submodule.eq_of_le_of_finrank_eq (ker_le_nil D) (by omega)).symm,
    by omega, by omega⟩

#print axioms rank_on_cycles
#print axioms zeros_at_least
#print axioms detect
end Harmonic
