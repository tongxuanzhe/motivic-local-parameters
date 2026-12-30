import TwoFibreStrip
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
Strip statements in the unitary variable. Only the last lemma uses
the conditional two-fibre argument. The rank-one change of level only
requires a strip statement for a primitive character.
-/
set_option autoImplicit false
open Complex Filter DirichletCharacter TwinZeros
noncomputable section
namespace StripAssembly

def OnLine (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, 0 < u.re → u.re < 1 → u.re ≠ 1 / 2 → f u ≠ 0

theorem OnLine.critical {f : ℂ → ℂ} (h : OnLine f)
    (u : ℂ) (lo : 0 < u.re) (hi : u.re < 1) (hz : f u = 0) : u.re = 1/2 := by
  by_contra hne
  exact h u lo hi hne hz

theorem OnLine.twist {f : ℂ → ℂ} (h : OnLine f) (t : ℝ) :
    OnLine (fun u => f (u + t * I)) := by
  intro u lo hi off
  exact h _ (by simpa using lo) (by simpa using hi) (by simpa using off)

theorem OnLine.tate {f : ℂ → ℂ} (h : OnLine f) (w : ℤ) (t : ℝ) (s : ℂ)
    (lo : (w:ℝ)/2 < s.re) (hi : s.re < (w:ℝ)/2 + 1)
    (hz : f (s - (w:ℂ)/2 + t * I) = 0) : s.re = ((w:ℝ) + 1)/2 := by
  have m : (s - (w:ℂ)/2).re = s.re - (w:ℝ)/2 := by simp
  have e := (h.twist t).critical (s - (w:ℂ)/2) (by linarith) (by linarith) hz
  linarith

theorem OnLine.mul {f g : ℂ → ℂ} (a : OnLine f) (b : OnLine g) :
    OnLine (fun u => f u * g u) :=
  fun u l r n => mul_ne_zero (a u l r n) (b u l r n)

theorem OnLine.div {f g : ℂ → ℂ} (a : OnLine f) (b : OnLine g) :
    OnLine (fun u => f u / g u) :=
  fun u l r n => div_ne_zero (a u l r n) (b u l r n)

theorem OnLine.prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, OnLine (f i)) : OnLine (fun u => ∏ i ∈ s, f i u) :=
  fun u l r n => Finset.prod_ne_zero_iff.mpr (fun i hi => h i hi u l r n)

theorem OnLine.of_factorization {f g : ℂ → ℂ} (h : OnLine g)
    (e : ∀ u : ℂ, 0 < u.re → u.re < 1 → u.re ≠ 1 / 2 → f u = g u) :
    OnLine f := by
  intro u l r n
  rw [e u l r n]
  exact h u l r n

/-- Deletion of a normalized Euler root cannot create an open-strip zero. -/
theorem omit_root {p : ℕ} (hp : 1 < p) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {u : ℂ} (lo : 0 < u.re) : 1 - z * (p:ℂ) ^ (-u) ≠ 0 := by
  have hn : ‖z * (p:ℂ) ^ (-u)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by omega : 0 < p), neg_re]
    exact (mul_le_of_le_one_left (by positivity) hz).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_neg_of_pos lo))
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hn
  exact lt_irrefl _ hn

theorem OnLine.change_level {q N : ℕ} [NeZero q] [NeZero N]
    (dv : q ∣ N) {χ : DirichletCharacter ℂ q} (h : OnLine χ.LFunction) :
    OnLine (DirichletCharacter.changeLevel dv χ).LFunction := by
  intro u lo hi off
  have hu : u ≠ 1 := by rintro rfl; simp at hi
  rw [LFunction_changeLevel dv χ (.inr hu)]
  apply mul_ne_zero (h u lo hi off)
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    omit_root (Nat.prime_of_mem_primeFactors hp).one_lt (χ.norm_le_one p) lo

theorem conductor_reduction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (h : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
       ψ.IsPrimitive → OnLine ψ.LFunction) : OnLine χ.LFunction := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have a := (h _ _ χ.primitiveCharacter_isPrimitive).change_level χ.conductor_dvd_level
  rw [χ.changeLevel_primitiveCharacter] at a
  exact a

open TwinZeros.Double

theorem from_two_fibres {ι α κ D A : Type*} [AddCommGroup D] [Module ℝ D]
    [CommRing A] [Algebra ℝ A] [Algebra ℂ A] {G : Geometry D A} {E : Errors A}
    {sized : (ℕ → D) → Prop} {n : ℕ} {C : Charts ι}
    {T : TestSpace C α} {F : Filter κ} [F.NeBot]
    {H : κ → Double.Level G E sized n C} {f L : ℂ → ℂ}
    (produce : Production T F H L) (complete : Completion ((n:ℝ)+1) f L) :
    OnLine (fun u => f (u + (n:ℂ)/2)) :=
  fun u l r off hz => off (unitary_strip produce complete u l r hz)

end StripAssembly
