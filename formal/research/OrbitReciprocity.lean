import Challenge
import OrbitEvidence
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
A transfer from common orbits or tagged spectra at all but finitely many primes to one automorphic
object and to the entire finite-place parameter. The only two arithmetic
inputs to 'one_form' are named hypotheses in constantterm/gln at
2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474. The example uses Challenge
placeholders, not the proof archive. The data at good primes are also hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry
open OrbitFactor
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsWeilDeligne)

namespace OrbitTransfer
variable {F : Fld} [NumberField F] {ℓ ℓ' r : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]
  (σ : PadicAlgCl ℓ ≃+* ℂ) (σ' : PadicAlgCl ℓ' ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
  (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ'))

def Paired : Prop :=
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
    ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
      OrbitFactor.Common ((ρ g⁻¹).val.map σ.toRingHom) ((ρ' g⁻¹).val.map σ'.toRingHom)

theorem transfer {A : AutomorphicTensorProduct.Isob F} (h : Matches σ ρ A)
    (data : Paired σ σ' ρ ρ') : Matches σ' ρ' A := by
  filter_upwards [h, data] with v hv dv
  refine ⟨hv.1, ?_⟩
  intro P hm ho g hg
  exact (OrbitFactor.compare_roots σ.toRingHom σ'.toRingHom (dv P hm ho g hg)).symm.trans
    (hv.2 P hm ho g hg)

variable (i : Qb ≃ₐ[F] AlgebraicClosure F)

def Full (A : AutomorphicTensorProduct.Isob F) : Prop :=
  Matches σ ρ A ∧ (∀ A₁, Matches σ ρ A₁ → A = A₁) ∧
  (IsIrreducible ρ ↔ A.card = 1) ∧
  (∃ wt, IsExact σ (ρ.comp i.autCongr.toMonoidHom) A wt) ∧
  ∀ v V, IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V →
    V.IsFrobeniusSemisimple

theorem full_of_match (recip : IsobaricReciprocity)
    (geo : IsGeometric ρ) (ss : IsSemisimple ρ)
    {A : AutomorphicTensorProduct.Isob F} (h : Matches σ ρ A) : Full σ ρ i A := by
  have R := recip.2 F i ℓ σ
  obtain ⟨_, hir, hex⟩ := R.compatible r ρ A geo ss h
  exact ⟨h, fun A₁ h₁ => R.form_unique r ρ A A₁ h h₁, hir, hex,
    R.frobenius r ρ geo ss⟩

def AllLocal : Prop :=
  ∀ v V V', IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V →
    IsWeilDeligne (ρ'.comp i.autCongr.toMonoidHom) v V' →
      (V.map σ.toRingHom).Iso (V'.map σ'.toRingHom)

/-- The automorphic witness is chosen before quantifying over other
realizations. The same rank as the reference is allowed to be zero. -/
def Conclusion : Prop :=
  ∃ A : AutomorphicTensorProduct.Isob F,
    IsLAlgebraic A ∧ AutomorphicTensorProduct.rank A = r ∧ Full σ ρ i A ∧
    ∀ (l : ℕ) [Fact l.Prime] (τ : PadicAlgCl l ≃+* ℂ)
      (R : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl l)),
      IsGeometric R → IsSemisimple R → Paired σ τ ρ R →
      Full τ R i A ∧ AllLocal σ τ ρ R i

theorem one_form (recip : IsobaricReciprocity) (indep : IsobaricIndependence)
    (geo : IsGeometric ρ) (ss : IsSemisimple ρ) : Conclusion σ ρ i := by
  have D := recip.2 F i ℓ σ
  obtain ⟨A, halg, h⟩ := D.automorphic r ρ geo ss
  refine ⟨A, halg, D.rank r ρ A h, full_of_match σ ρ i recip geo ss h, ?_⟩
  intro l hp τ R geo' ss' data
  have h' := transfer σ τ ρ R h data
  exact ⟨full_of_match τ R i recip geo' ss' h',
    indep F i ℓ l σ τ r ρ R A geo ss geo' ss' h h'⟩

example (geo : IsGeometric ρ) (ss : IsSemisimple ρ) : Conclusion σ ρ i :=
  one_form σ ρ i Results.automorphic_to_galois.2.1
    Results.automorphic_to_galois.2.2.1.1 geo ss

#print axioms transfer
#print axioms full_of_match
#print axioms one_form
end OrbitTransfer


/-! Report the direct dependencies on sorryAx reachable from each tested declaration.
This check runs against the isolated statement package. -/
set_option maxHeartbeats 50000000
open Lean Elab Command

namespace TransferAudit

def audit (start : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let axs ← collectAxioms start
  logInfo m!"{start} uses {axs}"
  if !(axs.contains ``sorryAx) then return
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut todo := #[(start, [start])]
  let mut index := 0
  let mut count := 0
  while index < todo.size do
    let (n, path) := todo[index]!
    index := index + 1
    let some info := env.find? n | continue
    let deps := info.getUsedConstantsAsSet
    if deps.contains ``sorryAx then
      count := count + 1
      if count ≤ 3 then
        let line := String.intercalate " -> " (path.reverse.map toString)
        logInfo m!"path {line}"
      else
        logInfo m!"direct {n}"
    for d in deps do
      if d != ``sorryAx && !seen.contains d then
        seen := seen.insert d
        if (← collectAxioms d).contains ``sorryAx then
          todo := todo.push (d, d :: path)
  logInfo m!"{start}: {count} immediate users of sorryAx in dependency closure"

run_cmd do
  for c in [``OrbitTransfer.transfer, ``OrbitTransfer.full_of_match,
            ``OrbitTransfer.one_form] do
    audit c

end TransferAudit
