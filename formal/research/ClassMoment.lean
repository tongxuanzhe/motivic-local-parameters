import ClassFibre
import Mathlib.Analysis.Fourier.ZMod

/-!
Combining the finite class selector with Fourier inversion on the
unramified cyclic coordinate. The input is the difference of two
characters tested against all twists of one permutation representation.
-/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace ClassMoment

variable {N : ℕ} [NeZero N] {H D A X : Type*}
    [Group H] [Group D] [CommGroup A] [Finite H] [Fintype X]

theorem fibre_zero (m : ZMod N → ℂ)
    (h : ∀ a : ZMod N, ∑ r : ZMod N, ZMod.stdAddChar (-(r * a)) • m r = 0)
    (j : ZMod N) : m j = 0 := by
  have eq : ZMod.dft m = 0 := by funext a; exact h a
  have z : m = 0 := ZMod.dft.injective (eq.trans (map_zero ZMod.dft).symm)
  exact congrFun z j

theorem moment_zero (π : H →* D) (u : H →* A)
    (inj : ∀ a b : H, π a = π b → u a = u b → a = b)
    (onto : Function.Surjective π) (x : H) (power : π x ^ orderOf (u x) = 1)
    (f : D → ℂ) (central : ∀ a b, IsConj a b → f a = f b)
    (y : X → H) (contains : ∃ i, y i = x) (same : ∀ i, u (y i) = u x)
    (zero : ∑ i, f (π (y i)) * (ClassFibre.count x (y i) : ℂ) = 0) :
    f (π x) = 0 := by
  have rel : f (π x) * (↑(∑ i, ClassFibre.count x (y i)) : ℂ) = 0 := by
    rw [Nat.cast_sum, mul_sum, ← zero]
    refine sum_congr rfl fun i _ => ?_
    by_cases eq : IsConj (π x) (π (y i))
    · rw [central _ _ eq]
    · rw [ClassFibre.indicator π u inj onto power (same i)]
      simp only [eq, ↓reduceIte, Nat.cast_zero, mul_zero]
  obtain ⟨i, hi⟩ := contains
  have pos : 0 < ∑ i, ClassFibre.count x (y i) :=
    lt_of_lt_of_le (by rw [hi]; exact ClassFibre.count_pos x)
      (single_le_sum (f := fun a => ClassFibre.count x (y a))
        (fun a _ => Nat.zero_le _) (mem_univ i))
  exact (mul_eq_zero.mp rel).resolve_right (Nat.cast_ne_zero.mpr pos.ne')

theorem separate (π : H →* D) (u : H →* A)
    (inj : ∀ a b : H, π a = π b → u a = u b → a = b)
    (onto : Function.Surjective π) (x : H) (power : π x ^ orderOf (u x) = 1)
    (f : D → ℂ) (central : ∀ a b, IsConj a b → f a = f b)
    (y : X → H) (contains : ∃ i, y i = x) (same : ∀ i, u (y i) = u x)
    (m : ZMod N → ℂ) (j : ZMod N)
    (at_j : m j = ∑ i, f (π (y i)) * (ClassFibre.count x (y i) : ℂ))
    (twists : ∀ a : ZMod N, ∑ r : ZMod N, ZMod.stdAddChar (-(r * a)) • m r = 0) :
    f (π x) = 0 :=
  moment_zero π u inj onto x power f central y contains same
    (at_j.symm.trans (fibre_zero m twists j))

end ClassMoment
