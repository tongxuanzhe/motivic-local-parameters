import TwinCompletion

/-!
Single-test interface for the two ordinary classes. The filter of levels
can encode both auxiliary places and common multiples of finite levels.
The conclusion is conditional on a construction for individual tests,
a uniform intersection inequality and the geometric data of Level.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Complex Filter
open scoped ComplexConjugate
noncomputable section
namespace TwinZeros

variable {ι α κ D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]

def weightTest (x : α → ℝ) (w : ℂ) (φ : α → ℂ) (a : α) :=
  φ a * Complex.exp (w * x a)

def moveTest (x : α → ℝ) (b : ℝ) (φ : α → ℂ) (a : α) :=
  Complex.exp ((b:ℂ) * x a) * φ a

theorem align_weight (r : ℝ) (w : ℂ) (x : α → ℝ) (φ : α → ℂ) :
    weightTest x (mirror r w) (moveTest x (2*w.re-r) φ) = weightTest x w φ := by
  have hw : ((2*w.re-r : ℝ) : ℂ) = w - mirror r w := by
    unfold mirror
    push_cast
    rw [Complex.re_eq_add_conj]
    ring
  funext a
  simp only [weightTest, moveTest, hw, align_test]

structure TestSpace (C : Charts ι) (α : Type*) where
  x : α → ℝ
  admissible : (α → ℂ) → Prop
  move : ∀ {φ}, admissible φ → ∀ b : ℝ, admissible (moveTest x b φ)
  eval : (α → ℂ) → ι → ℂ
  bump : ∀ w, ∃ φ, admissible φ ∧ ∃ i, 0 < C.K i ∧ eval (weightTest x w φ) i ≠ 0

variable {G : Geometry D A} {E : Errors A} {sized : (ℕ → D) → Prop}
  {n : ℕ} {C : Charts ι} {f L : ℂ → ℂ}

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
end TwinZeros
