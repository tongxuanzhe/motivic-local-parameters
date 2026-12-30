import FlagTrace
import Mathlib.Algebra.Polynomial.Coeff

/-! Recover the full product, take two successive differences, and evaluate the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace DworkFlag
open Polynomial Finset Matrix

def productP (m : ℚ) (k : ℕ) : ℚ[X] :=
  C m * ∏ j ∈ range k, (C (m-((j:ℚ)+1)) + C ((j:ℚ)+1)*X)

theorem mass_coeff (m : ℚ) (k i : ℕ) :
    (productP m k).coeff i = mass m k i := by
  induction k generalizing i with
  | zero => simp [productP,coeff_C,mass]
  | succ k ih =>
    have step : productP m (k+1) = C (m-((k:ℚ)+1)) * productP m k +
        C ((k:ℚ)+1) * (productP m k * X) := by
      unfold productP
      rw [prod_range_succ]
      ring
    rw [step,coeff_add,coeff_C_mul,coeff_C_mul,ih]
    cases i with
    | zero => rw [coeff_mul_X_zero,mul_zero,add_zero,mass]
    | succ i => rw [coeff_mul_X,ih,mass]

def subdiag (h i : ℕ) : ℚ :=
  let p := productP ((h:ℚ)+5) (h+4)
  p.coeff (i+1) - p.coeff (i+2)

def Jone (h : ℕ) : ℚ :=
  trace ((((shift (h+4) 1 (up h))ᵀ)^3) *
    bracket (shift (h+4) 1 (fun _ => 1)) (shift (h+4) 2 (subdiag h)))

theorem trace_gap (h : ℕ) :
    Jone h = gap h (mass ((h:ℚ)+5) (h+4)) := by
  rw [Jone,detect_trace,gap]
  apply sum_congr rfl
  intro i _
  have hw : wt (K:=ℚ) h i = weight ((h:ℚ)+5) i := by
    unfold wt weight
    ring
  rw [hw]
  congr 1
  simp only [subdiag,mass_coeff]
  ring

theorem trace_closed (h : ℕ) :
    let m := (h:ℚ)+5
    Jone h = -(m^(h+2))*((m-4)*(m-3)*(m-2)*(m-1)*(m+1)*(3*m^2+3*m+2))/8 := by
  rw [trace_gap]
  exact first_coefficient h

theorem trace_strict (h : ℕ) : Jone h < 0 := by
  rw [trace_gap]
  exact first_negative h

end DworkFlag
#print axioms DworkFlag.mass_coeff
#print axioms DworkFlag.trace_gap
#print axioms DworkFlag.trace_closed
#print axioms DworkFlag.trace_strict
