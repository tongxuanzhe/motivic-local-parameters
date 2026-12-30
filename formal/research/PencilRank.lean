import HarmonicTrace
import PencilSums

/-! The crossing kernel and the one-layer defect. -/
set_option autoImplicit false
noncomputable section
namespace Harmonic
open Module LinearMap Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
   [FiniteDimensional K V]

theorem relative (W B : Submodule K V) (hb : B ≤ W) :
    finrank K (W ⧸ B.comap W.subtype) + finrank K B = finrank K W := by
  have a := Submodule.finrank_quotient_add_finrank (B.comap W.subtype)
  have h := Submodule.finrank_map_subtype_eq W (B.comap W.subtype)
  rw [Submodule.map_comap_eq,Submodule.range_subtype] at h
  rw [inf_eq_right.mpr hb] at h
  rw [h]
  exact a

/-- Identify the two central columns by u and put M' = u⁻¹ M. -/
theorem crossing (P M' J : Module.End K V)
    (pj : P * J = 0) (m : J.range ≤ M'.range) :
    let W : Submodule K V := P.ker ⊓ M'.range
    finrank K ((P * M').range) + finrank K J.range +
      finrank K (W ⧸ J.range.comap W.subtype) = finrank K M'.range := by
  let W : Submodule K V := P.ker ⊓ M'.range
  have j : J.range ≤ W := le_inf (by
    intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun pj y)) m
  have a := rank_on_cycles P M'.range
  rw [← LinearMap.range_comp] at a
  have c := relative W J.range j
  change finrank K (P.comp M').range + finrank K J.range +
    finrank K (W ⧸ J.range.comap W.subtype) = _
  change finrank K (P.comp M').range + finrank K W = _ at a
  omega

theorem no_defect (n : ℕ) (k f r : ℕ → ℤ)
    (positive : ∀ i ∈ range n, 0 ≤ k (i+1))
    (lower : ∀ i ∈ range n, r (i+1) ≤ f (i+1))
    (bound : StratumRanks.moment n f + StratumRanks.moment n k ≤ StratumRanks.moment n r) :
    ∀ i ∈ range n, k (i+1) = 0 ∧ r (i+1) = f (i+1) := by
  let t (i : ℕ) := ((i : ℤ) + 1) * (f (i+1) + k (i+1) - r (i+1))
  have nn (i : ℕ) (hi : i ∈ range n) : 0 ≤ t i :=
    mul_nonneg (by omega) (by linarith only [lower i hi,positive i hi])
  have h : (∑ i ∈ range n, t i) ≤ 0 := by
    simp only [t, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    exact sub_nonpos.mpr bound
  intro i hi
  have z := (single_le_sum nn hi).trans h
  have y : f (i+1) + k (i+1) - r (i+1) ≤ 0 :=
    nonpos_of_mul_nonpos_right z (by omega : 0 < (i : ℤ)+1)
  have x := positive i hi
  have u := lower i hi
  omega

#print axioms relative
#print axioms crossing
#print axioms no_defect
end Harmonic
