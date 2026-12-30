import Challenge

/-!
Pointwise conditional projection. No application of the public statement
is included here. Use Results.Main in a complete proof tree at revision
2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474. See PhasePointAudit for the
separate dependency report against the statement package.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Matrix
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry
open scoped Classical

namespace PhasePoint
variable {F : Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

def point (w : ℤ) : ℂ := (w : ℂ) / 2 + 3 / 4

def OnRight (D : LocalFactors F) (w : ℤ) (m : ℕ) (Λ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Λ {s : ℂ | (w : ℝ) / 2 < s.re} ∧
  ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
    HasProd (fun v => (D.linv v s)⁻¹)
      (Λ s / (((s - w / 2) * (s - w / 2 - 1)) ^ m * D.gamma w s))

def Agrees (D : LocalFactors F) (w : ℤ) (Λ Λ' : ℂ → ℂ) : Prop :=
  (∀ᶠ v in cofinite, D.eps v = 1) ∧
  Λ (point w) = D.epsilon w (point w) * Λ' (1 - point w)

def Calibration (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) : Prop :=
  ∃ m D D' Λ Λ', IsSerreFactors σ R D w ∧ IsSerreFactors σ (dual R) D' (-w) ∧
    OnRight D w m Λ ∧ OnRight D' (-w) m Λ' ∧ Agrees D w Λ Λ'

theorem restrict_right {D : LocalFactors F} {w : ℤ} {m : ℕ} {Λ : ℂ → ℂ}
    (h : IsLambda D w m Λ) : OnRight D w m Λ :=
  ⟨h.entire.differentiableOn, h.product⟩

theorem one_value {σ : PadicAlgCl ℓ ≃+* ℂ}
    {R : Gal(Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {w : ℤ} {m : ℕ}
    {D D' : LocalFactors F} {Λ Λ' : ℂ → ℂ}
    (h : IsFunctionalEquation σ R w m D D' Λ Λ') : Calibration σ R w :=
  ⟨m, D, D', Λ, Λ', h.factors.1, h.factors_dual.1, restrict_right h.lambda,
    restrict_right h.lambda_dual, h.epsilon.1, h.equation (point w)⟩

def AllCalibrations : Prop :=
  ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (l : ℕ) [Fact l.Prime] (σ : PadicAlgCl l ≃+* ℂ) (n : ℕ)
    (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl l)) (w : ℤ),
    IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsPure σ R w →
    Calibration σ R w

theorem calibrations (h : PureFunctionalEquation) : AllCalibrations := by
  intro k _ c l _ σ n R w hg hp
  obtain ⟨_, _, _, _, _, _, hD⟩ := (h k c l σ n R w hg hp).2.2.2.2
  exact one_value hD

theorem extract (h : FunctionalEquation) :
    LocalConstantsAreDeligne ∧ AllCalibrations :=
  ⟨h.2.1, calibrations h.2.2.2.2.1⟩

end PhasePoint
