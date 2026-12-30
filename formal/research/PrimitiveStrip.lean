import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import StripAssembly

/-!
The imports use the proof modules of the ERH development, not a statement bundle.
Primitive and imprimitive Dirichlet characters are covered at every positive level.
For a general Artin factor, regularity below does not rule out a pole on the line.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open OAI.NumberTheory OAI.NumberTheory.ExtendedRiemannHypothesis
open Complex DirichletCharacter StripAssembly
noncomputable section
namespace ArithmeticStrip

theorem rational : _root_.RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem primitive (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : OnLine χ.LFunction := by
  intro s lo hi off hs
  refine off (GRH.generalized_riemann_hypothesis q χ hχ s hs ?_)
  rintro ⟨z, -, hz⟩
  have hr : (z:ℝ) = s.re := by simpa using congrArg Complex.re hz
  have a : (0:ℤ) < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
  have b : z < (1:ℤ) := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
  omega

theorem dirichlet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    OnLine χ.LFunction := conductor_reduction χ primitive

theorem shifted_dirichlet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℤ) (t : ℝ) (s : ℂ) (lo : (w:ℝ)/2 < s.re) (hi : s.re < (w:ℝ)/2 + 1)
    (hz : χ.LFunction (s - (w:ℂ)/2 + t * I) = 0) : s.re = ((w:ℝ) + 1)/2 :=
  (dirichlet χ).tate w t s lo hi hz

theorem dedekind (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ)
    (hZ : ERH.IsDedekindZeta K Z) : OnLine Z :=
  fun s lo hi off hs => off (ERH.extended_riemann_hypothesis K Z hZ s lo hi hs)

theorem hecke (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) :
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ OnLine L := by
  obtain ⟨D, hd, h⟩ := exists_heckeLFunction K χ
  refine ⟨D, hd, fun S => ?_⟩
  obtain ⟨L, hl, ha, hr⟩ := h S
  exact ⟨L, hl, ha, fun u l r n => (hr u l r n).2⟩

theorem artin (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V) :
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1/2 → AnalyticAt ℂ L s) ∧
      OnLine L := by
  obtain ⟨D, hd, h⟩ := exists_artinLFunction K F V ρ
  refine ⟨D, hd, fun S => ?_⟩
  obtain ⟨L, hl, hr⟩ := h S
  exact ⟨L, hl, fun s l r n => (hr s l r n).1, fun s l r n => (hr s l r n).2⟩

/-- Combine arbitrary positive conductors and arbitrary real unitary shifts
with factors having their own strip proofs. Equality is required only away
from the central line, inside the open strip. -/
theorem mixed {ι κ : Type*} (c : Finset ι) (a : Finset κ)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (χ : ∀ i, DirichletCharacter ℂ (q i))
    (t : ι → ℝ) (f : κ → ℂ → ℂ) (h : ∀ j ∈ a, OnLine (f j))
    (L : ℂ → ℂ)
    (eqn : ∀ u : ℂ, 0 < u.re → u.re < 1 → u.re ≠ 1/2 →
        L u = (∏ i ∈ c, (χ i).LFunction (u + t i * I)) * ∏ j ∈ a, f j u) :
    OnLine L := by
  have hd : OnLine (fun u => ∏ i ∈ c, (χ i).LFunction (u + t i * I)) :=
    OnLine.prod (s := c) (f := fun i u => (χ i).LFunction (u + t i * I))
      (fun i _ => (dirichlet (χ i)).twist (t i))
  exact (hd.mul (OnLine.prod h)).of_factorization eqn

end ArithmeticStrip
