/-
One cover suffices at each tested scale. Adapted from
MumfordTate/F/SensorProof.lean in openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676 (Apache-2.0).
The prime threshold precedes the choice of exponent. The scale threshold
precedes the choice of representation, cover, gauge and Frobenius.
-/
import FrobeniusInputs

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open L Compiler Slots MatrixApprox Matrix Filter Experiment
open Arith (Often)

variable {T J : Type} [DecidableEq T] [Fintype T] [DecidableEq J] [Fintype J]
  [Nonempty T]

/-- No demand for models at levels other than the one used below.
The level can even be chosen after the sample cardinality threshold. -/
def SingleCoverBound (C : Core T J) (s H : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ f : ℕ, ∀ᶠ k : ℕ in atTop,
  ∀ (ρ : GQ →* GL T ZHat) (n : ℕ) [NeZero n] (l : Level C ρ n),
  GoodModel C.toBase l.A p →
  ∀ (κ : qbar →+* ℂ_[p]) (A : GL T ℂ_[p]) (g : GQ),
  CrystalGauge C A → MatchesFrob κ g →
  ∀ (I : Type) [Fintype I] (v : I → T × Fin s → QZ)
    (Λ : Matrix (T × Fin s) (T × Fin s) qbar) (h : ℝ),
    Fintype.card I ≤ k ^ Fintype.card (T × Fin s) →
    n • v = 0 →
    Good (across s C.P) H 0 k v (Λ.map qbar.val) h →
  ∀ (w a : ℕ) (W : Matrix (T × Fin s) (Fin w) qbar)
    (Y : Matrix (T × Fin s) (Fin a) ℂ_[p])
    (D : Matrix (Fin w ⊕ Fin a) (T × Fin s) ℂ_[p]),
    (stretches s f A).val * Λ.map κ = (W.map κ).fromCols Y * D →
    ¬ Often (1/H) fun σ =>
      Λ.map σ = Λ ∧
      Often (1/H) fun τ =>
        W.map τ = W ∧
        ∀ Z : Matrix (T × Fin s) (Fin a) ℂ,
        Terminal (across s C.P) H 0 k
          (fun i => mv (across s (ρ τ)).val
            (mv (stretches s f (ρ g)).val (mv (across s (ρ σ)).val (v i))))
          ((W.map qbar.val).fromCols Z)

theorem singleCover (C : Core T J) {s H : ℕ} (hs : 0 < s) (hH : 2 ≤ H) :
    SingleCoverBound C s H := by
  obtain ⟨pack, cost, block, slotsKit, stretchKit⟩ := localSensorInputs
  let : PackingPrinciple := pack
  let : ComplexityTheorem := cost
  let : BlockTheorem := block
  let : SlotTheorem := slotsKit
  let : Stretch := stretchKit
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨B,hB⟩ := ComplexityTheorem.finite C
  obtain ⟨c,hc⟩ := Costs.exists_of_large (le_max_left 100 (max B (max H s)))
  obtain ⟨kit⟩ := nonempty_kit (c := c) (hB.mono (by omega))
  have small : Fintype.card (Fin s) ≤ c.B := by rw [Fintype.card_fin]; omega
  have bot : 1 ≤ (H : ℝ) := Nat.one_le_cast.mpr (by omega)
  have top : (H : ℝ) ≤ c.B := Nat.cast_le.mpr (by omega)
  have first := c.half (M := 1) (t := 0) (t' := 1/2) le_rfl le_rfl
    (by norm_num) (by norm_num) bot top
  unfold SingleCoverBound
  filter_upwards [loadable kit first.ge, Stretch.run C] with p hp transport hp' f
  obtain ⟨M,lim⟩ := (Set.finite_range fun i : Fin s => (copies p f i : ℝ)).bddAbove
  have size (i : Fin s) : copies p f i ≤ max 1 M :=
    le_max_of_le_right (lim (Set.mem_range_self i))
  have second := c.half (le_max_left 1 M) (t := 1/2) (by norm_num)
    le_rfl (by norm_num) bot top
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c.threshold (2 * c.B * max 1 M)))] with k bound
  intro ρ n hn l hl κ A g hA hg I hI v Λ h count annih good w a W Y D factor votes
  obtain ⟨chosen⟩ := BlockTheorem.supply l
  have trans := transport hA hg hl chosen
  rw [Fintype.card_prod (α := T)] at count
  classical
  refine clash small bot top first hp second size bound trans count annih good
    (L := wider (Fin a) W) ?_ ?_
  · exact ⟨fromCols 0 Y, D, by rw [wider_fill_right]; exact factor⟩
  · refine votes.mono le_rfl (fun _ ⟨hΛ,tail⟩ => ⟨hΛ, ?_⟩)
    refine tail.mono le_rfl (fun _ ⟨hW,term⟩ => ⟨wider_fixed hW _, ?_⟩)
    intro Z
    rw [wider_fill]
    exact term _

#print axioms singleCover
end OAI.NumberTheory.Transcendence.MumfordTate.F
