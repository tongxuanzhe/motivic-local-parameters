import HarmonicRank
set_option autoImplicit false
noncomputable section
namespace Harmonic
open Module LinearMap Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A trace-determined polynomial, normalized to be 1 at zero. -/
theorem normalize {b : ℕ} {p : K[X]} (h : p.natTrailingDegree = b)
    (ne : p.coeff b ≠ 0) :
    ∃ q : K[X], q.coeff 0 = 1 ∧ X ^ b * q = C (p.coeff b)⁻¹ * p := by
  have dvd : X ^ b ∣ p := X_pow_dvd_iff.mpr fun d hd ↦
    coeff_eq_zero_of_lt_natTrailingDegree (hd.trans_eq h.symm)
  obtain ⟨a, ha⟩ := dvd
  have ha0 : a.coeff 0 = p.coeff b := by
    rw [ha]
    simpa using (coeff_X_pow_mul a b 0).symm
  refine ⟨C (p.coeff b)⁻¹ * a, ?_, ?_⟩
  · rw [coeff_C_mul, ha0, inv_mul_cancel₀ ne]
  · calc
      X ^ b * (C (p.coeff b)⁻¹ * a) = C (p.coeff b)⁻¹ * (X ^ b * a) := mul_left_comm ..
      _ = _ := by rw [← ha]

variable (D : Module.End K V)

omit [FiniteDimensional K V] in
lemma stable_eval (B : Submodule K V)
    (stable : ∀ x ∈ B, D x ∈ B) {x : V} (hx : x ∈ B) (t : K[X]) :
    (aeval D t) x ∈ B := by
  induction t using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact B.add_mem ha hb
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply]
    apply B.smul_mem
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact stable _ ih

omit [FiniteDimensional K V] in
lemma diff {q : K[X]} (h : q.coeff 0 = 1) :
    ∃ U : Module.End K V, aeval D q - 1 = U * D ∧ D * U = U * D ∧
      ∀ B : Submodule K V, (∀ x ∈ B, D x ∈ B) → ∀ x ∈ B, U x ∈ B := by
  obtain ⟨u,hu⟩ : X ∣ q - 1 := X_dvd_iff.mpr (by simp [h])
  have c : D * aeval D u = aeval D u * D := by
    simpa only [map_mul, aeval_X] using congrArg (aeval D) (mul_comm X u)
  refine ⟨aeval D u, ?_, c, fun B hb x hx ↦ stable_eval D B hb hx u⟩
  rw [← map_one (aeval (R := K) D), ← map_sub, hu, map_mul, aeval_X, c]

theorem kills {b : ℕ} {q : K[X]}
    (form : X ^ b * q = C (D.charpoly.coeff b)⁻¹ * D.charpoly)
    (nil : D.maxGenEigenspace 0 = D.ker) :
    D * aeval D q = 0 ∧ aeval D q * D = 0 := by
  have h : D ^ b * aeval D q = 0 := by
    simpa only [map_mul, map_pow, aeval_X, aeval_self_charpoly, mul_zero]
      using congrArg (aeval D) form
  have c : D * aeval D q = aeval D q * D := by
    simpa only [map_mul, aeval_X] using congrArg (aeval D) (mul_comm X q)
  suffices z : D * aeval D q = 0 from ⟨z, c.symm.trans z⟩
  apply LinearMap.ext
  intro x
  change D (aeval D q x) = 0
  apply LinearMap.mem_ker.mp
  rw [← nil, Module.End.mem_maxGenEigenspace]
  refine ⟨b, ?_⟩
  simpa only [zero_smul,sub_zero,Module.End.mul_apply,LinearMap.zero_apply] using
    DFunLike.congr_fun h x

#print axioms normalize
#print axioms stable_eval
#print axioms diff
#print axioms kills
end Harmonic
