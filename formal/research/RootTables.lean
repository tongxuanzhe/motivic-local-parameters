import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Function

/-! Recovery of a multiset of normalized roots, including repeated roots,
    from a tagged observation and one more power table. -/
namespace RootTables
open Multiset
variable {G : Type*} [CommGroup G] {L M : ℕ}

theorem point {a b : G} (hc : L.Coprime M) (h : a^L = b^L) (k : a^M = b^M) :
    a = b := by
  have l : (a/b)^L = 1 := by rw [div_pow, h, div_self']
  have m : (a/b)^M = 1 := by rw [div_pow, k, div_self']
  have q := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one l) (orderOf_dvd_of_pow_eq_one m)
  rw [hc.gcd_eq_one] at q
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one q))

theorem unmapped {A B : Type*} [Nonempty A] (f : A → B)
    {Z : Set A} {P Q : Multiset A} (hi : Set.InjOn f Z)
    (hp : ∀ a ∈ P, a ∈ Z) (hq : ∀ a ∈ Q, a ∈ Z) (he : P.map f = Q.map f) : P = Q := by
  let g := Function.invFunOn f Z
  have cancel (R : Multiset A) (hr : ∀ a ∈ R, a ∈ Z) :
      (R.map f).map g = R := by
    rw [map_map]
    exact (Multiset.map_congr (g := id) rfl
      (fun a ha => hi.leftInvOn_invFunOn (hr a ha))).trans (map_id _)
  rw [← cancel P hp, he, cancel Q hq]

/-- Only separation on the arithmetic table S is needed. -/
def Sep (L M : ℕ) (S : Multiset G) : Prop :=
  ∀ b ∈ S, ∀ c ∈ S, (b^M)^L = (c^M)^L → b^M = c^M

theorem Sep.plain {S : Multiset G} (h : Sep L M S) (hc : L.Coprime M) :
    Set.InjOn (fun a : G => a^L) {a | a ∈ S} := by
  intro b hb c hc' eq
  refine point hc eq (h b hb c hc' ?_)
  change b^L = c^L at eq
  rw [← pow_mul, ← pow_mul, Nat.mul_comm M L, pow_mul, pow_mul, eq]

theorem pair {R S : Multiset G} (h : Sep L M S) (hc : L.Coprime M)
    (hl : R.map (fun a => a^L) = S.map (fun a => a^L))
    (hm : R.map (fun a => a^M) = S.map (fun a => a^M)) : R = S := by
  refine unmapped _ (h.plain hc) ?_ (fun _ hs => hs) hl
  intro a ha
  have h1 : a^L ∈ S.map (fun a => a^L) := by
    rw [← hl]
    exact mem_map.mpr ⟨a,ha,rfl⟩
  have h2 : a^M ∈ S.map (fun a => a^M) := by
    rw [← hm]
    exact mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨b,hb,eb⟩ := mem_map.mp h1
  obtain ⟨c,hd,ec⟩ := mem_map.mp h2
  have he : b^M = c^M := by
    apply h b hb c hd
    rw [ec, ← pow_mul, ← pow_mul, Nat.mul_comm M L, pow_mul, pow_mul, eb]
  have hh := point hc eb (he.trans ec)
  exact hh ▸ hb

def raw (P : Multiset (G × G)) := P.map Prod.snd
def observed (P : Multiset (G × G)) := P.map (fun x => x.1 * x.2)
def labelled (L : ℕ) (P : Multiset (G × G)) : Prop :=
  ∀ x ∈ P, x.1 ^ L = 1

theorem labelled.power {P : Multiset (G × G)} (hp : labelled L P) :
    (observed P).map (fun a => a^L) = (raw P).map (fun a => a^L) := by
  simp only [observed, raw, map_map]
  apply Multiset.map_congr rfl
  intro x hx
  simp only [Function.comp_apply, mul_pow, hp x hx, one_mul]

/-- The second components are the original roots, the first components
    are phases. Both tables may have arbitrary repeated entries. -/
theorem recover {P Q : Multiset (G × G)} (hp : labelled L P) (hq : labelled L Q)
    (hc : L.Coprime M) (h : Sep L M (raw Q))
    (ho : observed P = observed Q)
    (hm : (raw P).map (fun a => a^M) = (raw Q).map (fun a => a^M)) : P = Q := by
  have he := pair h hc (hp.power.symm.trans (by rw [ho, hq.power])) hm
  let Z := {x : G × G | x.1^L = 1 ∧ x.2 ∈ raw Q}
  have hi : Set.InjOn (fun x : G × G => x.1*x.2) Z := by
    intro x hx y hy hxy
    have h1 := congrArg (fun z => z^L) hxy
    simp only [mul_pow, hx.1, hy.1, one_mul] at h1
    have e : x.2 = y.2 := h.plain hc hx.2 hy.2 h1
    change x.1*x.2 = y.1*y.2 at hxy
    rw [e] at hxy
    exact Prod.ext (mul_right_cancel hxy) e
  refine unmapped _ hi ?_ ?_ ho
  · intro x hx
    refine ⟨hp x hx, ?_⟩
    rw [← he]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  · intro x hx
    exact ⟨hq x hx,mem_map.mpr ⟨x,hx,rfl⟩⟩

end RootTables

namespace RootTables
open Polynomial Module IntermediateField
variable {K : Type*} [Field K] [CharZero K] {L M : ℕ}

theorem small_field (hL : L.Prime) [FiniteDimensional ℚ K]
    (hd : finrank ℚ K < L - 1) (x : K) (hx : x^L = 1) : x = 1 := by
  by_contra hn
  have : Fact (Nat.Prime L) := ⟨hL⟩
  have he := orderOf_eq_prime hx hn
  have h : IsPrimitiveRoot x L := he ▸ IsPrimitiveRoot.orderOf x
  have hm := h.lcm_totient_le_finrank h
    (show Irreducible (cyclotomic (Nat.lcm L L) ℚ) by
      rw [Nat.lcm_self]
      exact cyclotomic.irreducible_rat hL.pos)
  rw [Nat.lcm_self, Nat.totient_prime hL] at hm
  exact hd.not_ge hm

theorem sep_of_polynomial (hL : L.Prime) (f : ℚ[X]) (hf : f ≠ 0)
    (hd : f.natDegree^2 < L-1) (c : Kˣ) {S : Multiset Kˣ}
    (hs : ∀ x ∈ S, aeval (↑(c*x) : K) f = 0) :
    Sep L M S := by
  intro a ha b hb he
  let x : K := ↑(c*a)
  let y : K := ↑(c*b)
  have hx : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨f,hf,hs a ha⟩).isIntegral
  have hy : IsIntegral ℚ y := (show IsAlgebraic ℚ y from ⟨f,hf,hs b hb⟩).isIntegral
  have := IntermediateField.adjoin.finiteDimensional hx
  have := IntermediateField.adjoin.finiteDimensional hy
  let E : IntermediateField ℚ K := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  have : FiniteDimensional ℚ E := by unfold E; infer_instance
  have ef : finrank ℚ E < L - 1 := by
    apply lt_of_le_of_lt (IntermediateField.finrank_sup_le ℚ⟮x⟯ ℚ⟮y⟯)
    refine lt_of_le_of_lt ?_ hd
    rw [sq, IntermediateField.adjoin.finrank hx, IntermediateField.adjoin.finrank hy]
    exact Nat.mul_le_mul (natDegree_le_of_dvd (minpoly.dvd ℚ x (hs a ha)) hf)
      (natDegree_le_of_dvd (minpoly.dvd ℚ y (hs b hb)) hf)
  have xa : x ∈ E := (show ℚ⟮x⟯ ≤ E from le_sup_left) (mem_adjoin_simple_self ℚ x)
  have yb : y ∈ E := (show ℚ⟮y⟯ ≤ E from le_sup_right) (mem_adjoin_simple_self ℚ y)
  let t := (a^M)/(b^M)
  have tm : (t : K) ∈ E := by
    have et : t = ((c*a)/(c*b))^M := by simp [t, div_pow]
    rw [et, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
    exact pow_mem (E.div_mem xa yb) M
  have ht : t^L = 1 := by unfold t; rw [div_pow, he, div_self']
  have u : (⟨t,tm⟩ : E)^L = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow]
    exact (Units.val_pow_eq_pow_val t L).symm.trans (congrArg Units.val ht)
  have v := small_field hL ef (⟨t,tm⟩ : E) u
  have v1 : t = 1 := Units.ext (congrArg Subtype.val v)
  exact div_eq_one.mp v1

/-- No algebraicity assumption on the proposed raw roots or the common normalization. -/
theorem recover_of_polynomial {P Q : Multiset (Kˣ × Kˣ)}
    (hp : labelled L P) (hq : labelled L Q) (hL : L.Prime) (hc : L.Coprime M)
    (f : ℚ[X]) (hf : f ≠ 0) (hd : f.natDegree^2 < L-1) (c : Kˣ)
    (hs : ∀ x ∈ raw Q, aeval (↑(c*x) : K) f = 0)
    (ho : observed P = observed Q)
    (hm : (raw P).map (fun a => a^M) = (raw Q).map (fun a => a^M)) : P = Q :=
  recover hp hq hc (sep_of_polynomial hL f hf hd c hs) ho hm

end RootTables
