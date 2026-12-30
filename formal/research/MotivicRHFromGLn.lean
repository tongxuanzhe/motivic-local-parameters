import Challenge
import MotivicAnalyticData

/-!
Conditional extraction from the constantterm/gln statement at
2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474. To use the actual project
replace "import Challenge" by "import Results.Main" in that project.
The examples apply the named external results. The named theorems
keep their arithmetic inputs as explicit hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.Projector (combination IsAutomorphicMotive IsRealisation)
open MotivicXi
open scoped ComplexConjugate

namespace MotivicExtract

variable {k : Fld} [NumberField k]

def arch (D : LocalFactors k) (w : ℤ) (z : ℂ) := D.gamma w (z + w / 2)

def Normalized (D : LocalFactors k) (w : ℤ) (t : ℕ) : Prop :=
  ∃ (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    IsCompleted D w (Multiset.replicate t 0) C η Λ ∧
    MotivicXi.Conclusion (fun v z => D.linv v (z + w / 2)) (arch D w) w t C η Λ

theorem normalize {D : LocalFactors k} {w : ℤ} {t : ℕ}
    (hc : ∃ C η Λ, IsCompleted D w (Multiset.replicate t 0) C η Λ) :
    Normalized D w t := by
  obtain ⟨C, η, Λ, h⟩ := hc
  refine ⟨C, η, Λ, h, ?_⟩
  exact MotivicXi.extract _ _ _ _ _ _ _ h.completes h.zeros

/-- The common completed function is chosen before all realizations. -/
def TheoremForProjectors : Prop :=
  ∀ (K : Fld) [NumberField K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ),
  IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : Chow.Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ),
        IsIdempotentElem (combination (Chow.Correspondence.act ℓ i) p j)) →
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (Chow.Correspondence.act ℓ i) p) m n P ∧
      ∀ τ : E →+* ℂ, ∃ A U D t, Projector.IsLFunction (n := n) τ (i + 2 * m) A U D t ∧
        Normalized D (i + 2 * m) t ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ)
            (c : Qb ≃ₐ[K] AlgebraicClosure K) (σ : PadicAlgCl ℓ ≃+* ℂ)
            (R : Gal(Qb/K) →* GL (Fin n) (PadicAlgCl ℓ)),
          (∀ a, σ (j a) = τ a) →
          IsRealisation (combination (Chow.Correspondence.act ℓ i) p j) m R →
          Projector.IsGaloisSide (i + 2 * m) A U D t c σ R

theorem from_projectors (input : Chow.Motives) : TheoremForProjectors := by
  intro K instK X f d hX E instE nfE p i m hp
  obtain ⟨n, P, hm⟩ := input K X f d hX E p i m hp
  refine ⟨n, P, hm, ?_⟩
  intro τ
  obtain ⟨A, U, D, t, hL, hR⟩ := hm.lFunction τ
  exact ⟨A, U, D, t, hL, normalize hL.completed, hR⟩

theorem from_motive_result (input : Chow.MotiveResult) : TheoremForProjectors :=
  from_projectors input.1.1.2.2.2.2.2

-- With the statement file, this only checks the implication and projection path.
example : TheoremForProjectors :=
  from_motive_result Results.hasse_weil_smooth_proper.2.2.1.1


/-- The representation route uses no algebraic-cycle hypothesis. -/
def ForRepresentation {F : Type} [Field F] [NumberField F]
    {ℓ n : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) (w : ℤ) : Prop :=
  ∃ (D : Field.Factors F) (t : ℕ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    Field.IsSerreFactors ι ρ D w ∧ Field.IsTateMultiplicity ρ w t ∧
    Field.IsCompleted D w (Multiset.replicate t 0) C η Λ ∧
    MotivicXi.Conclusion (fun v z => D.linv v (z + w / 2))
      (fun z => D.gamma w (z + w / 2)) w t C η Λ

def ForEveryPure : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ n : ℕ) [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) (w : ℤ),
    Model.Geometric ρ → Field.IsPure ι ρ w → ForRepresentation ι ρ w

theorem from_pure {ε : LocalCorrespondence.EpsilonFactorFunction}
    {rec : LocalCorrespondence.Rec}
    (input : ∀ (F : Type) [Field F] [NumberField F], Field.PureRepresentations ε rec F) :
    ForEveryPure := by
  intro F instF nfF ℓ n hl ι ρ w hg hp
  obtain ⟨⟨ψ, D, t, hf, hr⟩, _⟩ := input F ℓ n ι ρ w hg hp
  obtain ⟨C, η, Λ, h⟩ := hf.completed
  refine ⟨D, t, C, η, Λ, (hr.factors D).mpr rfl, hr.pole, h, ?_⟩
  exact MotivicXi.extract _ _ _ _ _ _ _ h.completes h.zeros

def ForSubquotients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (.of F))
    (d : ℕ), IsVariety d f → ∀ (ℓ i r : ℕ) [Fact ℓ.Prime]
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (m : ℤ),
    IsCohomology f i ρ →
    ∀ ρ', Field.IsTwist ρ m ρ' → ∀ (n : ℕ)
    (V : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)),
    IsSubquotient V ρ' → ∀ ι, ForRepresentation ι V (i + 2 * m)

theorem from_twist (hp : ForEveryPure)
    (ht : ∀ (F : Type) [Field F] [NumberField F], Field.TateTwistSubquotients F) :
    ForSubquotients := by
  intro F instF nfF X f d hx ℓ i r hℓ ρ m hρ ρ' he n V hV ι
  obtain ⟨hg, hw⟩ := (ht F X f d hx ℓ i r ρ m hρ).2 ρ' he n V hV
  exact hp F ℓ n ι V (i + 2 * m) hg (hw ι)

example : ForEveryPure ∧ ForSubquotients := by
  obtain ⟨a, ε, rec, h⟩ := Results.words.2.1.2.2.1
  have hglobal := Results.galois_to_automorphic a ε rec h
  have hp : ForEveryPure := from_pure (ε := ε) (rec := rec) (fun F _ _ => (hglobal F).2.1)
  exact ⟨hp, from_twist hp (fun F _ _ => (hglobal F).2.2)⟩

end MotivicExtract

#print axioms MotivicXi.Cleared.order_zero
#print axioms MotivicXi.Cleared.order_one
#print axioms MotivicXi.finiteL_order
#print axioms MotivicXi.Cleared.duality
#print axioms MotivicExtract.normalize
#print axioms MotivicExtract.from_motive_result
#print axioms Results.hasse_weil_smooth_proper
#print axioms MotivicXi.extract
#print axioms MotivicExtract.from_pure
#print axioms MotivicExtract.from_twist
#print axioms Results.galois_to_automorphic
