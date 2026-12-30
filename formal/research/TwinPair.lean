import TwinSign

/-!
A conditional implication with separate geometric and analytic interfaces.
An ordinary class may be tested against any second ordinary class with a
specified label. The second class may belong to a different Mellin parameter.
No location of zeros, reflection of classes or final sign conclusion is an input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Complex
open scoped ComplexConjugate
noncomputable section
namespace TwinZeros

variable {ι D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]

def mirror (r : ℝ) (s : ℂ) := (r : ℂ) - conj s

theorem mirror_re (r : ℝ) (s : ℂ) : (mirror r s).re = r - s.re := by
  simp [mirror]

theorem mirror_mirror (r : ℝ) (s : ℂ) : mirror r (mirror r s) = s := by
  simp [mirror]

/-- The real parameter x is the logarithm of the absolute determinant. -/
def label (s : ℂ) (x : ℝ) (a : ℂ) := Complex.exp (-s * x) * a

theorem label_shift (r : ℝ) (s : ℂ) (x : ℝ) (a : ℂ) :
    label (mirror r s) x a = (Real.exp ((2 * s.re - r) * x) : ℂ) * label s x a := by
  unfold label mirror
  rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  rw [Complex.re_eq_add_conj]
  ring

theorem align_test (w u : ℂ) (x : ℝ) (f : ℂ) :
    (Complex.exp ((w-u)*x) * f) * Complex.exp (u*x) = f * Complex.exp (w*x) := by
  rw [mul_comm _ f, mul_assoc, ← Complex.exp_add, sub_mul, sub_add_cancel]

/-- S is the sign-adjusted total of a chart test. Its domain is encoded
as a relation because not every function on the set of frames has a total. -/
structure Charts (ι : Type*) where
  height : ι → ℝ
  K : ι → ℝ
  nonneg : ∀ i, 0 ≤ K i
  S : (ι → ℝ) → ℝ → Prop
  positive : ∀ {f y}, S f y → (∀ i, 0 ≤ f i) → (∃ i, 0 < f i) → 0 < y

def Scaled (C : Charts ι) (L R : ι → ℂ) (b : ℝ) : Prop :=
  ∀ i, R i = (Real.exp (b * C.height i) : ℂ) * L i

def Weight (C : Charts ι) (L : ι → ℂ) (b : ℝ) (i : ι) :=
  C.K i * Real.exp (b * C.height i) * ‖L i‖^2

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
    Nonempty (LocalRows G E sized n (X-Y))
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
end TwinZeros
