import TwinStrip
import TwoRows
import FiniteCorrections

/-!
Conditional critical-line implication with only two local transitions.
No automorphy, construction of periods or arithmetic existence assertions
are proved here. No class at the reflected geometric chart is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Complex Filter
open scoped ComplexConjugate
noncomputable section
namespace TwinZeros.Short

variable {ι α κ D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]

/-- B is the real part of the signed intersection against complex
conjugation. Both periods in test have already absorbed the common sign. -/
structure Level (G : Geometry D A) (E : Errors A) (sized : (ℕ → D) → Prop)
    (n : ℕ) (C : Charts ι) where
  B : A →+ A →+ ℝ
  symm : ∀ x y, B x y = B y x
  sign : SignEstimate G E sized (n+1) (fun x => B x x)
  ordinary : A → (ι → ℂ) → Prop
  generated : ℂ → ℕ → A → (ι → ℂ) → Prop
  forget : ∀ {s k X L}, generated s k X L → ordinary X L
  rows : ∀ {X Y L R}, ordinary X L → ordinary Y R →
    Nonempty (ShortRows G E sized n (X-Y))
  t : ℝ
  tp : 0 < t
  test : ∀ {s k X L Y R b}, generated s k X L → ordinary Y R → Scaled C L R b →
    ∃ p : Period ((n:ℝ)+1) b t s k,
      (pairing p).re = B X Y ∧ C.S (Weight C L b) (iteratedDeriv (k+1) p.A s).re

variable {G : Geometry D A} {E : Errors A} {sized : (ℕ → D) → Prop}
  {n : ℕ} {C : Charts ι}

namespace Level
variable (H : Level G E sized n C) {s : ℂ} {k : ℕ} {X Y : A} {L R : ι → ℂ}

theorem isotropic (g : H.generated s k X L) (hs : 2 * s.re ≠ (n:ℝ)+1) :
    H.B X X = 0 := by
  have h : Scaled C L L 0 := fun i => by simp
  obtain ⟨p, hp, _⟩ := H.test g (H.forget g) h
  rw [← hp, self_zero p H.tp hs, zero_re]

theorem mixed_positive (g : H.generated s k X L) (u : H.ordinary Y R)
    (a : Scaled C L R (2*s.re-((n:ℝ)+1))) (hit : ∃ i, 0 < C.K i ∧ L i ≠ 0) :
    0 < H.B X Y := by
  obtain ⟨p, hp, hA⟩ := H.test g u a
  have pos : 0 < (iteratedDeriv (k+1) p.A s).re := by
    apply C.positive hA
    · intro i
      unfold Weight
      have := C.nonneg i
      positivity
    · obtain ⟨i, h, hw⟩ := hit
      refine ⟨i, ?_⟩
      unfold Weight
      have : 0 < ‖L i‖ := norm_pos_iff.mpr hw
      positivity
  rw [cross_value p H.tp] at pos
  have c : ((k:ℂ)+1) * H.t = (((k:ℝ)+1)*H.t : ℝ) := by push_cast; rfl
  rw [c, Complex.re_ofReal_mul, hp] at pos
  exact pos_of_mul_pos_right pos (mul_nonneg (by positivity) H.tp.le)

theorem no_twins (left : H.generated s k X L)
    (right : H.generated (mirror ((n:ℝ)+1) s) k Y R)
    (compatible : Scaled C L R (2*s.re-((n:ℝ)+1)))
    (hit : ∃ i, 0 < C.K i ∧ L i ≠ 0) : 2 * s.re = (n:ℝ)+1 := by
  by_contra h
  have h' : 2 * (mirror ((n:ℝ)+1) s).re ≠ (n:ℝ)+1 := by
    rw [mirror_re]
    intro e
    exact h (by linarith)
  have a := H.isotropic left h
  have b := H.isotropic right h'
  have c := H.mixed_positive left (H.forget right) compatible hit
  obtain ⟨p⟩ := H.rows (H.forget left) (H.forget right)
  have d : 0 ≤ H.B (X-Y) (X-Y) := p.nonnegative (Q := fun x => H.B x x) H.sign
  simp only [map_sub, AddMonoidHom.sub_apply, a, b, H.symm Y X] at d
  linarith

theorem matched_leading (a : ι → ℂ)
    (left : H.generated s k X (fun i => label s (C.height i) (a i)))
    (right : H.generated (mirror ((n:ℝ)+1) s) k Y
      (fun i => label (mirror ((n:ℝ)+1) s) (C.height i) (a i)))
    (hit : ∃ i, 0 < C.K i ∧ a i ≠ 0) : 2 * s.re = (n:ℝ)+1 := by
  apply H.no_twins left right (fun _ => label_shift ..)
  obtain ⟨i, hi, ha⟩ := hit
  exact ⟨i, hi, mul_ne_zero (Complex.exp_ne_zero _) ha⟩

end Level
#print axioms Level.isotropic
#print axioms Level.mixed_positive
#print axioms Level.matched_leading

variable {f L : ℂ → ℂ}

def Production (T : TestSpace C α) (F : Filter κ)
    (H : κ → Level G E sized n C) (L : ℂ → ℂ) : Prop :=
  ∀ (w : ℂ) (k : ℕ), Strip ((n:ℝ)+1) w → 2*w.re ≠ (n:ℝ)+1 →
    analyticOrderAt L w = (k:ℕ∞)+1 → ∀ φ, T.admissible φ →
    ∀ᶠ j in F, ∃ X, (H j).generated (((n:ℝ)+1:ℂ)-w) k X
      (fun i => label (((n:ℝ)+1:ℂ)-w) (C.height i) (T.eval (weightTest T.x w φ) i))

theorem order_pair_on_line {T : TestSpace C α} {F : Filter κ} [F.NeBot]
    {H : κ → Level G E sized n C} (produce : Production T F H L)
    {w : ℂ} (hw : Strip ((n:ℝ)+1) w) (k : ℕ)
    (ord : analyticOrderAt L w = (k:ℕ∞)+1)
    (ord' : analyticOrderAt L (mirror ((n:ℝ)+1) w) = (k:ℕ∞)+1) :
    2*w.re = (n:ℝ)+1 := by
  by_contra off
  have off' : 2*(mirror ((n:ℝ)+1) w).re ≠ (n:ℝ)+1 := by
    rw [mirror_re]
    intro h
    exact off (by linarith)
  obtain ⟨φ, ok, hit⟩ := T.bump w
  obtain ⟨j, ⟨X, hX⟩, Y, hY⟩ := ((produce w k hw off ord φ ok).and
    (produce _ k (mirror_strip hw) off' ord' _ (T.move ok (2*w.re-((n:ℝ)+1))))).exists
  have e : (((n:ℝ)+1:ℂ)-mirror ((n:ℝ)+1) w) =
      mirror ((n:ℝ)+1) (((n:ℝ)+1:ℂ)-w) := by simp [mirror]
  rw [e, align_weight] at hY
  have h := (H j).matched_leading (T.eval (weightTest T.x w φ)) hX hY hit
  rw [sub_re, add_re, ofReal_re, one_re] at h
  exact off (by linarith)

/-- The output uses the shifted Godement--Jacquet variable. -/
theorem critical_strip {T : TestSpace C α} {F : Filter κ} [F.NeBot]
    {H : κ → Level G E sized n C} (produce : Production T F H L)
    (complete : Completion ((n:ℝ)+1) f L)
    (w : ℂ) (hw : Strip ((n:ℝ)+1) w) (zero : f w = 0) :
    w.re = ((n:ℝ)+1)/2 := by
  obtain ⟨k, ord, ord'⟩ := complete.orders hw zero
  linarith [order_pair_on_line produce hw k ord ord']

/-- The standard unitary variable. -/
theorem unitary_strip {T : TestSpace C α} {F : Filter κ} [F.NeBot]
    {H : κ → Level G E sized n C} (produce : Production T F H L)
    (complete : Completion ((n:ℝ)+1) f L)
    (u : ℂ) (lo : 0 < u.re) (hi : u.re < 1) (zero : f (u + (n:ℂ)/2) = 0) :
    u.re = 1/2 := by
  have hs : Strip ((n:ℝ)+1) (u + (n:ℂ)/2) := by
    simp only [Strip, add_re, div_ofNat_re, natCast_re]
    constructor <;> linarith
  have e := critical_strip produce complete _ hs zero
  simp only [add_re, div_ofNat_re, natCast_re] at e
  linarith

#print axioms order_pair_on_line
#print axioms critical_strip
#print axioms unitary_strip
end TwinZeros.Short
