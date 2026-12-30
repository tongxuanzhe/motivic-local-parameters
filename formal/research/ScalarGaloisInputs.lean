import Challenge

/-!
Conditional projections for the scalar argument. This file only needs
the definitions. At constantterm/gln revision
2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474 replace the import by
  import Results.Main
to run in the actual proof tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Matrix Asymptotics
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical

namespace MotivicScalar
namespace Integral
open MainClauses.IntegralRep

/-- We need one estimate for the trace of a representation over the rationals.
    No information on the partial L-function is required in this statement. -/
def Estimate {n : ℕ} (ρ : Rep ℚ 2 n) (W m : ℕ) : Prop :=
  ∃ a : Place ℚ → ℤ,
    (∀ v σ, ρ.IsGood v → IsFrobenius v σ → (ρ.mat σ).trace = a v) ∧
    (fun x : ℝ =>
      (∑ᶠ v ∈ {v | ρ.IsGood v ∧ (norm v : ℝ) ≤ x}, a v * Real.log (norm v)) -
        m * x ^ (W / 2 + 1 : ℕ) / ((W / 2 : ℕ) + 1))
      =O[atTop] fun x => x ^ (((W : ℝ) + 1) / 2) * Real.log x ^ 2

def RationalEstimate : Prop :=
  ∀ (n : ℕ) (ρ : Rep ℚ 2 n) (W : ℕ),
    IsLeast {θ : ℝ | ρ.HasExponent θ} ((W : ℝ) / 2) →
    ∀ c : ρ.Series, Estimate ρ W (c.count (W / 2))

theorem estimate_of_bound (h : Riemann ℚ 2) : RationalEstimate := by
  intro n ρ W hθ c
  exact (h n ρ W hθ c).primeSum

/-- An auxiliary entire function of order at most one, with its identity
    required only in the region of absolute convergence. -/
def GrowthData {d : ℕ} (U : Rep ℚ 2 d) (ι : PadicAlgCl 2 →+* ℂ)
    (S : Set (Place ℚ)) (w m : ℕ) : Prop :=
  ∃ (D : CompletionData) (ξ : ℂ → ℂ),
    0 < D.Q ∧
    (∀ e ∈ D.R.num + D.R.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ ((w : ℝ) / 2)) ∧
    (∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → ∃ L,
      U.HasEulerProduct ι S s L ∧
      ξ s = ((s - w / 2) * (s - w / 2 - 1)) ^ m *
        ((D.Q : ℂ) ^ s * D.gamma w s * D.R.eval s * L)) ∧
    Differentiable ℂ ξ ∧
    ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖ξ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))

def RationalGrowth : Prop :=
  ∀ (n d : ℕ) (ρ : Rep ℚ 2 n) (U : Rep ℚ 2 d) (w : ℕ),
    ρ.IsIntegral → U.IsPiece ρ w → ∀ (c : U.Series) (ι S),
    ρ.IsOmitted U S → GrowthData U ι S w (c.count (w / 2))

theorem growth_of_auxiliary (h : FunctionalEquation ℚ 2) : RationalGrowth := by
  intro n d ρ U w hρ hU c ι S hS
  obtain ⟨D, ξ, hD⟩ := h n d ρ U w hρ hU c ι S hS
  have y := hD.completion
  exact ⟨D, ξ, y.Q_pos, y.norm_R, y.product, y.entire, y.order⟩

theorem take_two (h : MainClauses.IntegralRep.Main) : RationalEstimate ∧ RationalGrowth :=
  ⟨estimate_of_bound (h ℚ 2).riemann, growth_of_auxiliary (h ℚ 2).functionalEquation⟩

end Integral

namespace Geometric
open MainClauses.ArithmeticGeometry

variable {F : Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

def ProductData (D : LocalFactors F) (w : ℤ) (m : ℕ) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
  ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re →
    HasProd (fun v => (D.linv v s)⁻¹)
      (Λ s / (((s - w / 2) * (s - w / 2 - 1)) ^ m * D.gamma w s))

def ScalarData (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) (m : ℕ)
    (D D' : LocalFactors F) (Λ Λ' : ℂ → ℂ) : Prop :=
  IsSerreFactors σ R D w ∧ IsSerreFactors σ (dual R) D' (-w) ∧
  ProductData D w m Λ ∧ ProductData D' (-w) m Λ' ∧
  (∀ᶠ v in cofinite, D.eps v = 1) ∧
  (∃ (C : ℝ) (η : ℂ), 0 < C ∧ ‖η‖ = 1 ∧
    ∀ s, D.epsilon w s = η * (C : ℂ) ^ ((w + 1 : ℂ) / 2 - s)) ∧
  ∀ s, Λ s = D.epsilon w s * Λ' (1 - s)

theorem product_of_lambda {D : LocalFactors F} {w : ℤ} {m : ℕ} {Λ : ℂ → ℂ}
    (h : IsLambda D w m Λ) : ProductData D w m Λ :=
  ⟨h.entire, h.product⟩

theorem scalar_of_data {σ : PadicAlgCl ℓ ≃+* ℂ}
    {R : Gal(Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {w : ℤ} {m : ℕ}
    {D D' : LocalFactors F} {Λ Λ' : ℂ → ℂ}
    (h : IsFunctionalEquation σ R w m D D' Λ Λ') :
    ScalarData σ R w m D D' Λ Λ' := by
  obtain ⟨hcof, C, η, pos, _, hnorm, value⟩ := h.epsilon
  exact ⟨h.factors.1, h.factors_dual.1, product_of_lambda h.lambda,
    product_of_lambda h.lambda_dual, hcof, ⟨C, η, pos, hnorm, value⟩, h.equation⟩

def ScalarEquation : Prop :=
  ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (l : ℕ) [Fact l.Prime] (σ : PadicAlgCl l ≃+* ℂ) (n : ℕ)
    (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl l)) (w : ℤ),
    IsGeometric (R.comp c.autCongr.symm.toMonoidHom) → IsPure σ R w →
    ∃ m D D' Λ Λ', IsTateMultiplicity (R.comp c.autCongr.symm.toMonoidHom) w m ∧
      ScalarData σ R w m D D' Λ Λ'

theorem equation_of_pure (h : PureFunctionalEquation) : ScalarEquation := by
  intro k _ c l _ σ n R w hg hp
  obtain ⟨m, D, D', Λ, Λ', hm, hD⟩ := (h k c l σ n R w hg hp).2.2.2.2
  exact ⟨m, D, D', Λ, Λ', hm, scalar_of_data hD⟩

theorem take_two (h : FunctionalEquation) :
    LocalConstantsAreDeligne ∧ ScalarEquation :=
  ⟨h.2.1, equation_of_pure h.2.2.2.2.1⟩

end Geometric

def Inputs : Prop :=
  (Integral.RationalEstimate ∧ Integral.RationalGrowth) ∧
  (MainClauses.ArithmeticGeometry.LocalConstantsAreDeligne ∧ Geometric.ScalarEquation)

theorem extract (hI : MainClauses.IntegralRep.Main)
    (hF : MainClauses.ArithmeticGeometry.FunctionalEquation) : Inputs :=
  ⟨Integral.take_two hI, Geometric.take_two hF⟩

end MotivicScalar
