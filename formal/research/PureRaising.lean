import PureExtension

/-! Uniqueness of the raising operator and its forced Weil transformation law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PureWD
variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

namespace Triple
variable (T : Triple K M)

theorem no_positive_kernel {b : M} (hb : T.H b = (2:K) • b)
    (hf : T.F b = 0) (n : ℕ) (hn : (T.E^n) b = 0) : b = 0 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    have eq := T.move hb n
    rw [hn, hf, map_zero, map_zero, zero_sub, eq_comm, neg_eq_zero] at eq
    have hu : ((n:K)+1)*(2+n) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast Nat.succ_ne_zero n
      · rw [add_comm]
        exact_mod_cast Nat.succ_ne_zero (n+1)
    exact (smul_eq_zero.mp eq).resolve_left hu

theorem unique_up (hn : IsNilpotent T.E) {D : Module.End K M}
    (hh : gap T.H T.H D = (2:K) • D) (hf : gap T.F T.F D = 0) :
    D = 0 := by
  obtain ⟨n, h⟩ := nil_gap hn hn
  exact (onHom T T).no_positive_kernel hh hf n (by
    change (gap T.E T.E ^ n) D = 0
    rw [h, LinearMap.zero_apply])

theorem force_up (hn : IsNilpotent T.E)
    {l : M ≃ₗ[K] M} {c : K} (hc : c ≠ 0)
    (hh : ∀ x, l (T.H x) = T.H (l x))
    (hf : ∀ x, l (T.F x) = c • T.F (l x)) :
    ∀ x, l (T.E x) = c⁻¹ • T.E (l x) := by
  let D : Module.End K M := c • (conj l l T.E) - T.E
  have hd (x : M) : D (l x) = c • l (T.E x) - T.E (l x) := by
    dsimp [D]
    rw [conj_apply, l.symm_apply_apply]
  have hH : gap T.H T.H D = (2:K) • D := by
    ext y
    obtain ⟨x, rfl⟩ := l.surjective y
    rw [gap_apply, LinearMap.smul_apply, hd, ← hh x, hd, map_sub, map_smul, ← hh,
      T.raise, T.raise, hh x, map_add, map_smul]
    module
  have hf' (x : M) : T.F (l x) = c⁻¹ • l (T.F x) := by
    rw [hf, inv_smul_smul₀ hc]
  have hF : gap T.F T.F D = 0 := by
    ext y
    obtain ⟨x, rfl⟩ := l.surjective y
    rw [gap_apply, LinearMap.zero_apply, hd, hf' x, map_smul, hd, map_sub, map_smul,
      hf', smul_inv_smul₀ hc, T.comm, T.comm, map_sub, hh x, hf' x,
      map_smul, smul_sub, inv_smul_smul₀ hc]
    module
  have hzero := T.unique_up hn hH hF
  intro x
  have h := hd x
  rw [hzero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h
  rw [← h, inv_smul_smul₀ hc]

#print axioms no_positive_kernel
#print axioms unique_up
#print axioms force_up
end Triple
end PureWD
