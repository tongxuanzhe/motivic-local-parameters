import PureLowering
import Mathlib.Algebra.Module.Submodule.Ker

/-!
The single right inverse is fixed by all Weil operators, even though the
character, and the operator acting, can vary with the Weil element.
-/
noncomputable section
set_option autoImplicit false
namespace PureWD
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem scalar_power {R L : Module.End K M} {c : K}
    (h : ∀ v, R (L v) = c • L (R v)) (n : ℕ) (v : M) :
    R ((L^n) v) = c^n • (L^n) (R v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' L, Module.End.mul_apply, h, ih, map_smul,
      Module.End.mul_apply, smul_smul, pow_succ' c]

namespace Triple
variable (T : Triple K M)

theorem balanced {R : Module.End K M} {c : K} (h : c ≠ 0)
    (f : ∀ v, R (T.F v) = c • T.F (R v))
    (e : ∀ v, R (T.E v) = c⁻¹ • T.E (R v))
    {b : M} (hb : R b = c • b) (j : ℕ) :
    R ((T.E^(j+1)) ((T.F^j) b)) = (T.E^(j+1)) ((T.F^j) b) := by
  rw [scalar_power e, scalar_power f, hb, map_smul (T.F^j), smul_smul (c^j) c, ← pow_succ,
    map_smul, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h), one_smul]

theorem fixed {R : Module.End K M} {c : K} (h : c ≠ 0)
    (f : ∀ v, R (T.F v) = c • T.F (R v))
    (e : ∀ v, R (T.E v) = c⁻¹ • T.E (R v))
    {b : M} (hb : R b = c • b) (k n : ℕ) :
    R (T.solve b k n 0) = T.solve b k n 0 := by
  have m := T.solve_mem (b := b) (S := LinearMap.ker (R-1)) (by
    intro j
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact T.balanced h f e hb j) k n 0
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at m

theorem simultaneous [CharZero K] {I : Type*} {R : I → Module.End K M}
    {c : I → K} (h : ∀ g, c g ≠ 0)
    (f : ∀ g v, R g (T.F v) = c g • T.F (R g v))
    (e : ∀ g v, R g (T.E v) = (c g)⁻¹ • T.E (R g v))
    {b : M} (hb : ∀ g, R g b = c g • b)
    {k n : ℕ} (hk : T.H b = -((k:K)+1) • b) (hn : (T.F^n) b = 0) :
    ∃ t : M, T.F t = b ∧ ∀ g, R g t = t :=
  ⟨T.solve b k n 0, T.right_inverse hk hn, fun g => T.fixed (h g) (f g) (e g) (hb g) k n⟩

#print axioms fixed
#print axioms simultaneous
end Triple
end PureWD
