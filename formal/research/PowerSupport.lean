import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Coprime power maps force exponential growth of the support of a discrepancy. -/

set_option autoImplicit false
namespace LocalSpectra
open Finset

variable {G : Type*} [CommGroup G]

lemma split_powers {x y : G} {a b : ℕ} (h : a.Coprime b)
    (ha : y ^ a = x ^ a) (hb : y ^ b = x ^ b) : y = x := by
  have da : orderOf (y / x) ∣ a :=
    orderOf_dvd_of_pow_eq_one (by rw [div_pow, ha, div_self'])
  have db : orderOf (y / x) ∣ b :=
    orderOf_dvd_of_pow_eq_one (by rw [div_pow, hb, div_self'])
  have he := Nat.dvd_gcd da db
  rw [h.gcd_eq_one] at he
  have e := pow_orderOf_eq_one (y / x)
  rw [Nat.eq_one_of_dvd_one he, pow_one] at e
  exact div_eq_one.mp e

def Neighbours (E : Finset ℕ) (S : Finset G) : Prop :=
  ∀ a ∈ E, ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ y ^ a = x ^ a

lemma neighbours_filter {E : Finset ℕ} {S : Finset G} {m : ℕ}
    (hm : ∀ a ∈ E, a ∣ m) (h : Neighbours E S)
    (P : G → Prop) [DecidablePred P] :
    Neighbours E (S.filter (fun x => P (x ^ m))) := by
  intro a ha x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hne,hpow⟩ := h a ha x hx
  refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,hne,hpow⟩
  obtain ⟨k,hk⟩ := hm a ha
  simpa only [hk, pow_mul, hpow] using hp

theorem support_lower_bound {E : Finset ℕ} {S : Finset G}
    (h : Neighbours E S) (c : (E : Set ℕ).Pairwise Nat.Coprime)
    (n : S.Nonempty) : 2 ^ E.card ≤ S.card := by
  classical
  induction E using Finset.induction_on generalizing S with
  | empty => simpa using (Finset.card_pos.mpr n)
  | @insert a E ha ih =>
    let m := ∏ b ∈ E, b
    have hc : a.Coprime m := Nat.coprime_prod_right_iff.mpr fun b hb =>
      c (mem_insert_self a E) (mem_insert_of_mem hb) (by rintro rfl; contradiction)
    have hm : ∀ b ∈ E, b ∣ m := fun b hb => dvd_prod_of_mem id hb
    have h0 : Neighbours E S := fun b hb => h b (mem_insert_of_mem hb)
    have c0 : (E : Set ℕ).Pairwise Nat.Coprime :=
      c.mono (fun _ hg => mem_insert_of_mem hg)
    obtain ⟨x,hx⟩ := n
    obtain ⟨y,hy,hn,he⟩ := h a (mem_insert_self a E) x hx
    have hne : ¬y ^ m = x ^ m := fun e => hn (split_powers hc he e)
    have l := ih (neighbours_filter hm h0 (fun z => z = x ^ m)) c0
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have r := ih (neighbours_filter hm h0 (fun z => ¬z = x ^ m)) c0
      ⟨y,mem_filter.mpr ⟨hy,hne⟩⟩
    rw [card_insert_of_notMem ha, pow_succ, Nat.mul_two]
    exact (Nat.add_le_add l r).trans_eq
      (card_filter_add_card_filter_not (s := S) (fun z => z ^ m = x ^ m))

#print axioms split_powers
#print axioms neighbours_filter
#print axioms support_lower_bound
end LocalSpectra
