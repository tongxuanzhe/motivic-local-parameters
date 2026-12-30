import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Logic.Equiv.Prod

/-!
Permutation traces on one fibre of a finite group homomorphism.
The second coordinate forces conjugates in a prescribed cyclic subgroup
to be the chosen generator itself.
-/
set_option autoImplicit false
open scoped Classical
open MulAction
noncomputable section
namespace ClassFibre

variable {H D A : Type*} [Group H] [Group D] [CommGroup A]

def count (x y : H) : ℕ :=
  Nat.card (fixedBy (H ⧸ Subgroup.zpowers x) y)

theorem count_pos [Finite H] (x : H) : 0 < count x x := by
  refine Nat.card_pos_iff.mpr ⟨?_, inferInstance⟩
  refine ⟨⟨QuotientGroup.mk (1 : H), mem_fixedBy.mpr ?_⟩⟩
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
  simpa only [smul_eq_mul, mul_one, inv_one, one_mul] using
    (Subgroup.mem_zpowers x)

theorem count_conj (x a : H) : count x (a * x * a⁻¹) = count x x := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm a) ?_
  intro q
  change q ∈ fixedBy _ x ↔ a • q ∈ fixedBy _ (a * x * a⁻¹)
  rw [mem_fixedBy, mem_fixedBy, mul_smul, inv_smul_smul, mul_smul]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (MulAction.toPerm a).injective h

variable (π : H →* D) (u : H →* A)
  (inj : ∀ a b : H, π a = π b → u a = u b → a = b)
  (onto : Function.Surjective π)
  {x y : H} (full : π x ^ orderOf (u x) = 1) (same : u y = u x)

include inj full in
theorem order_eq : orderOf x = orderOf (u x) := by
  apply Nat.dvd_antisymm _ (orderOf_map_dvd u x)
  apply orderOf_dvd_of_pow_eq_one
  apply inj
  · simpa only [map_pow, map_one] using full
  · simp only [map_pow, map_one, pow_orderOf_eq_one]

include inj full same in
theorem unique_power (mem : y ∈ Subgroup.zpowers x) : y = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
  rw [map_zpow] at same
  have e : (u x) ^ k = u x ^ (1:ℤ) := by simpa using same
  have h : x ^ k = x ^ (1:ℤ) := by
    rw [zpow_eq_zpow_iff_modEq, order_eq π u inj full]
    exact zpow_eq_zpow_iff_modEq.mp e
  simpa using h

include inj full same in
theorem fixed_iff (a : H) :
    (QuotientGroup.mk a : H ⧸ Subgroup.zpowers x) ∈
      fixedBy _ y ↔ y * a = a * x := by
  rw [mem_fixedBy, MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm,
    QuotientGroup.eq]
  have tag : u (a⁻¹ * (y * a)) = u x := by
    rw [map_mul, map_inv, map_mul, same, mul_comm (u x), inv_mul_cancel_left]
  constructor
  · intro mem
    exact inv_mul_eq_iff_eq_mul.mp (unique_power π u inj full tag mem)
  · intro e
    rw [e, inv_mul_cancel_left]
    exact Subgroup.mem_zpowers x

include inj onto same in
theorem lift_conj (h : IsConj (π x) (π y)) : IsConj x y := by
  obtain ⟨d, eq⟩ := isConj_iff.mp h
  obtain ⟨a, rfl⟩ := onto d
  refine isConj_iff.mpr ⟨a, inj _ _ ?_ ?_⟩
  · simpa only [map_mul, map_inv] using eq
  · rw [map_mul, map_inv, map_mul, same, mul_comm (u a), mul_inv_cancel_right]

include inj onto full same in
theorem indicator :
    count x y = if IsConj (π x) (π y) then count x x else 0 := by
  split
  next h =>
    obtain ⟨a, rfl⟩ := isConj_iff.mp (lift_conj π u inj onto same h)
    exact count_conj x a
  next h =>
    have empty : fixedBy (H ⧸ Subgroup.zpowers x) y = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      intro mem
      have eq := (fixed_iff π u inj full same a).mp mem
      apply h
      refine isConj_iff.mpr ⟨π a, ?_⟩
      rw [← map_mul, ← eq, map_mul, mul_inv_cancel_right]
    simp [count, empty]

include inj full in
theorem count_mul_order :
    count x x * orderOf (u x) =
      Nat.card (Subgroup.centralizer ({x} : Set H)) := by
  let S := Subgroup.zpowers x
  let e := S.groupEquivQuotientProdSubgroup
  have h : ∀ a : H, a ∈ Subgroup.centralizer ({x} : Set H) ↔
      (e a).1 ∈ fixedBy (H ⧸ S) x := by
    intro a
    change _ ↔ (QuotientGroup.mk a : H ⧸ Subgroup.zpowers x) ∈ fixedBy _ x
    rw [fixed_iff π u inj full (y := x) rfl, Subgroup.mem_centralizer_iff]
    simp
  let f : (Subgroup.centralizer ({x} : Set H)) ≃
      {q : (H ⧸ S) × S // q.1 ∈ fixedBy (H ⧸ S) x} := Equiv.subtypeEquiv e h
  let g : (Subgroup.centralizer ({x} : Set H)) ≃
      (fixedBy (H ⧸ S) x) × S := f.trans Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Nat.card_congr g, Nat.card_prod]
  unfold S
  rw [Nat.card_zpowers, order_eq π u inj full]
  rfl

include inj full in
theorem dimension_mul_order :
    Nat.card (H ⧸ Subgroup.zpowers x) * orderOf (u x) = Nat.card H := by
  have eq := (Subgroup.zpowers x).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers, order_eq π u inj full] at eq
  exact eq.symm

include inj full in
theorem dimension_of_card [Finite H] {m : ℕ}
    (h : Nat.card H = m * orderOf (u x)) :
    Nat.card (H ⧸ Subgroup.zpowers x) = m := by
  have pos : 0 < orderOf (u x) := by
    rw [← order_eq π u inj full]
    exact orderOf_pos x
  exact Nat.eq_of_mul_eq_mul_right pos ((dimension_mul_order π u inj full).trans h)

theorem cyclic_order {a : A} {k e b : ℕ} (k0 : k ≠ 0) (b0 : 0 < b)
    (h : orderOf a = e * b) (g : Nat.gcd (e*b) k = b) :
    orderOf (a ^ k) = e := by
  rw [orderOf_pow' _ k0, h, g, Nat.mul_div_cancel _ b0]

theorem cyclic_order_full {a : A} {k e : ℕ} (k0 : 0 < k)
    (h : orderOf a = e * k) : orderOf (a ^ k) = e :=
  cyclic_order k0.ne' k0 h (Nat.gcd_eq_right (dvd_mul_left _ _))

include inj onto same in
theorem selector [Finite H] {a : A} {k e b m : ℕ} (k0 : k ≠ 0) (b0 : 0 < b)
    (ha : orderOf a = e * b) (g : Nat.gcd (e*b) k = b)
    (hx : u x = a ^ k) (hexp : π x ^ e = 1) (size : Nat.card H = m * e) :
    0 < count x x ∧
    count x y = (if IsConj (π x) (π y) then count x x else 0) ∧
    count x x * e = Nat.card (Subgroup.centralizer ({x} : Set H)) ∧
    Nat.card (H ⧸ Subgroup.zpowers x) = m := by
  have order : orderOf (u x) = e := by rw [hx, cyclic_order k0 b0 ha g]
  have h : π x ^ orderOf (u x) = 1 := by rw [order, hexp]
  exact ⟨count_pos x, indicator π u inj onto h same,
    by simpa only [order] using count_mul_order π u inj h,
    dimension_of_card π u inj h (by rw [order, size])⟩

end ClassFibre
