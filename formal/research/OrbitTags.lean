import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
Recovery of labelled multisets, with multiplicity.  The tag a and the
weight w are chosen before the spectra.  In applications w is a finite
valuation, and IsUnitAt says that every root is a unit at that place.
-/
set_option autoImplicit false
noncomputable section
namespace Spectrum
variable {I K Γ : Type*} [Fintype I] [Field K]

def pack (a : I → K) (B : I → Multiset K) : Multiset K :=
  ∑ i, (B i).map (a i * ·)

structure Tag (I K Γ : Type*) [Field K] where
  a : I → K
  w : K → Γ
  nz : ∀ i, a i ≠ 0
  sep : Function.Injective (w ∘ a)

namespace Tag
variable (T : Tag I K Γ)

def IsUnitAt (B : I → Multiset K) : Prop :=
  ∀ j, ∀ y ∈ B j, ∀ x, T.w (x*y) = T.w x

open scoped Classical in
def cut (i : I) : Multiset K →+ Multiset K where
  toFun := Multiset.filter (fun z => T.w z = T.w (T.a i))
  map_add' := Multiset.filter_add _
  map_zero' := Multiset.filter_zero _

theorem cut_pack {B : I → Multiset K} (units : T.IsUnitAt B) (i : I) :
    T.cut i (pack T.a B) = (B i).map (T.a i * ·) := by
  classical
  rw [pack, map_sum, Finset.sum_eq_single i]
  · apply Multiset.filter_eq_self.mpr
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact units i y hy _
  · intro j _ h
    apply Multiset.filter_eq_nil.mpr
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    intro eq
    exact h (T.sep ((units j y hy (T.a j)).symm.trans eq))
  · simp

theorem recover {B D : I → Multiset K} (ub : T.IsUnitAt B)
    (ud : T.IsUnitAt D) (same : pack T.a B = pack T.a D) : B = D := by
  funext i
  apply Multiset.map_injective (f := (T.a i * ·)) (mul_right_injective₀ (T.nz i))
  rw [← T.cut_pack ub i, ← T.cut_pack ud i, same]

end Tag

def mapAdd (f : K → K) : Multiset K →+ Multiset K where
  toFun := Multiset.map f
  map_add' := Multiset.map_add _
  map_zero' := Multiset.map_zero _

theorem permute {a : I → K} (B : I → Multiset K) (σ : K ≃+* K)
    (e : I ≃ I) (he : ∀ i, σ (a i) = a (e i)) :
    (pack a B).map σ = pack a (fun j => (B (e.symm j)).map σ) := by
  change (mapAdd σ) (pack a B) = _
  rw [pack, map_sum, pack]
  rw [← Equiv.sum_comp e (fun j => ((B (e.symm j)).map σ).map (a j * ·))]
  apply Finset.sum_congr rfl
  intro i _
  change ((B i).map (a i * ·)).map σ = _
  rw [Multiset.map_map, e.symm_apply_apply, Multiset.map_map]
  congr 1
  ext y
  simp [he]

theorem equivariant (T : Tag I K Γ) (B : I → Multiset K)
    (ub : T.IsUnitAt B) (σ : K ≃+* K) (e : I ≃ I)
    (he : ∀ i, σ (T.a i) = T.a (e i))
    (us : ∀ j, ∀ y ∈ B j, ∀ x, T.w (x*σ y) = T.w x)
    (stable : (pack T.a B).map σ = pack T.a B) :
    ∀ i, (B i).map σ = B (e i) := by
  rw [permute B σ e he] at stable
  have h := T.recover (B := fun j => (B (e.symm j)).map σ) (by
    intro j y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    exact us _ z hz) ub stable
  intro i
  simpa using congrFun h (e i)

#print axioms Tag.cut_pack
#print axioms Tag.recover
#print axioms permute
#print axioms equivariant
end Spectrum
