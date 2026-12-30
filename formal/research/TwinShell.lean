import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Complex Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace TwinZeros

/-!
Two elementary local identities for the shell relation. No bound on a zero
multiplicity is used. The assumptions name the two Mellin transforms and
their Taylor coefficients, without using a zero-location theorem.
-/

def multiplier (r b t : ℝ) (s u : ℂ) : ℂ :=
  1 - Complex.exp (((r : ℂ) + b - conj s - u) * t)

theorem mulAnalytic (r b t : ℝ) (s : ℂ) :
    AnalyticAt ℂ (multiplier r b t s) s := by
  unfold multiplier
  fun_prop

theorem apart (r t : ℝ) (s : ℂ) (ht : 0 < t) (hs : 2 * s.re ≠ r) :
    multiplier r 0 t s s ≠ 0 := by
  unfold multiplier
  intro h
  have eq := congrArg norm (sub_eq_zero.mp h).symm
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff, Complex.mul_re] at eq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, ofReal_zero, add_zero, mul_zero, sub_zero] at eq
  have h' := (mul_eq_zero.mp eq).resolve_right ht.ne'
  exact hs (by linarith)

theorem together (r t : ℝ) (s : ℂ) :
    multiplier r (2 * s.re - r) t s s = 0 ∧
    deriv (multiplier r (2 * s.re - r) t s) s = t := by
  have hz : (r : ℂ) + ((2 * s.re - r : ℝ) : ℂ) - conj s - s = 0 := by
    push_cast
    rw [Complex.re_eq_add_conj]
    ring
  let a : ℂ := (r : ℂ) + ((2 * s.re - r : ℝ) : ℂ) - conj s
  have dg := (((hasDerivAt_id' s).const_sub a).mul_const (t : ℂ)).cexp.const_sub (1 : ℂ)
  constructor
  · unfold multiplier
    rw [hz, zero_mul, Complex.exp_zero, sub_self]
  · change deriv (fun u : ℂ => 1 - Complex.exp ((a - u) * t)) s = t
    rw [dg.deriv]
    rw [show a - s = 0 from hz, zero_mul, Complex.exp_zero]
    ring

def VanishesThrough (M : ℂ → ℂ) (s : ℂ) (k : ℕ) : Prop :=
  ∀ i ≤ k, iteratedDeriv i M s = 0

theorem regular_drop {F M A : ℂ → ℂ} {s : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ F s) (hm : AnalyticAt ℂ M s) (he : F * M = A)
    (nz : F s ≠ 0) (v : VanishesThrough A s k) :
    iteratedDeriv k M s = 0 := by
  subst A
  have hOrder := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (n := k+1) (hf.mul hm)).2 (fun i hi => v i (Nat.le_of_lt_succ hi))
  rw [analyticOrderAt_mul hf hm, hf.analyticOrderAt_eq_zero.mpr nz, zero_add] at hOrder
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hm).1 hOrder k (by omega)

theorem simple_drop {F M A : ℂ → ℂ} {s : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ F s) (hm : AnalyticAt ℂ M s) (he : F * M = A)
    (hz : F s = 0) (nd : deriv F s ≠ 0) (v : VanishesThrough A s k) :
    iteratedDeriv (k+1) A s = ((k:ℂ)+1) * deriv F s * iteratedDeriv k M s := by
  subst A
  have hOrder := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (n := k+1) (hf.mul hm)).2 (fun i hi => v i (Nat.le_of_lt_succ hi))
  have hM : (k : ℕ∞) ≤ analyticOrderAt M s := by
    rw [analyticOrderAt_mul hf hm, hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz nd,
      Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞)] at hOrder
    simpa using hOrder
  have low := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hm).1 hM
  rw [iteratedDeriv_mul hf.contDiffAt hm.contDiffAt, Finset.sum_eq_single_of_mem 1
    (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_one]
  · intro j hj ne
    by_cases h0 : j = 0
    · simp [h0, hz]
    · have lt := Finset.mem_range.mp hj
      rw [low (k+1-j) (by omega), mul_zero]

/-- One finite difference, with the isolated shell on the right. -/
structure Period (r b t : ℝ) (s : ℂ) (k : ℕ) where
  M : ℂ → ℂ
  A : ℂ → ℂ
  regular : AnalyticAt ℂ M s
  relation : multiplier r b t s * M = A
  lower : VanishesThrough A s k

variable {r b t : ℝ} {s : ℂ} {k : ℕ}

def pairing (p : Period r b t s k) : ℂ := iteratedDeriv k p.M s

theorem self_zero (p : Period r 0 t s k) (ht : 0 < t) (hs : 2 * s.re ≠ r) :
    pairing p = 0 :=
  regular_drop (mulAnalytic ..) p.regular p.relation (apart r t s ht hs) p.lower

theorem cross_value (p : Period r (2 * s.re - r) t s k) (ht : 0 < t) :
    iteratedDeriv (k+1) p.A s = ((k:ℂ)+1) * t * pairing p := by
  obtain ⟨hz, hd⟩ := together r t s
  have nd : deriv (multiplier r (2 * s.re - r) t s) s ≠ 0 := by
    simpa [hd] using ht.ne'
  rw [simple_drop (mulAnalytic ..) p.regular p.relation hz nd p.lower, hd]
  rfl

#print axioms self_zero
#print axioms cross_value

end TwinZeros
