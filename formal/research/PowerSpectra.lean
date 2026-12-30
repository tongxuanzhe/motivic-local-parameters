import PowerSupport

/-! Equality of small multisets follows from equality of sufficiently many
    pairwise coprime power multisets. Multiplicities are retained. -/

set_option autoImplicit false
namespace LocalSpectra
variable {G : Type*} [CommGroup G] [DecidableEq G]

omit [CommGroup G] in
lemma cancel_map {A B : Multiset G} {f : G → G} (h : A.map f = B.map f) :
    (A-B).map f = (B-A).map f := by
  apply add_right_cancel (b := (A ∩ B).map f)
  rw [← Multiset.map_add, ← Multiset.map_add, Multiset.sub_add_inter,
    Multiset.inter_comm A B, Multiset.sub_add_inter, h]

lemma next_of_pow {A B : Multiset G} {a : ℕ}
    (h : A.map (· ^ a) = B.map (· ^ a)) {x : G} (hx : x ∈ A-B) :
    ∃ y ∈ B-A, y ≠ x ∧ y ^ a = x ^ a := by
  have h' : x ^ a ∈ (A-B).map (· ^ a) :=
    Multiset.mem_map.mpr ⟨x,hx,rfl⟩
  rw [cancel_map h] at h'
  obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp h'
  refine ⟨y,hy,?_,he⟩
  rintro rfl
  exact (Multiset.mem_sub.mp hx).asymm (Multiset.mem_sub.mp hy)

lemma mismatch_neighbours {E : Finset ℕ} {A B : Multiset G}
    (h : ∀ a ∈ E, A.map (· ^ a) = B.map (· ^ a)) :
    Neighbours E ((A-B)+(B-A)).toFinset := by
  intro a ha x hx
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with ha' | hb'
  · obtain ⟨y,hy,hn,he⟩ := next_of_pow (h a ha) ha'
    exact ⟨y,Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr hy)),hn,he⟩
  · obtain ⟨y,hy,hn,he⟩ := next_of_pow (h a ha).symm hb'
    exact ⟨y,Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hy)),hn,he⟩

theorem power_spectra {E : Finset ℕ} {A B : Multiset G}
    (c : (E : Set ℕ).Pairwise Nat.Coprime)
    (h : ∀ a ∈ E, A.map (· ^ a) = B.map (· ^ a))
    (small : A.card + B.card < 2 ^ E.card) : A = B := by
  have hne : ¬ ((A-B)+(B-A)).toFinset.Nonempty := by
    intro ne
    have low := support_lower_bound (mismatch_neighbours h) c ne
    have up := low.trans (Multiset.toFinset_card_le _)
    rw [Multiset.card_add] at up
    exact small.not_ge (up.trans (Nat.add_le_add
      (Multiset.card_le_card (Multiset.sub_le_self _ _))
      (Multiset.card_le_card (Multiset.sub_le_self _ _))))
  have hz := Multiset.toFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
  have : (A-B) = 0 ∧ (B-A) = 0 := by simpa using hz
  have m := Multiset.sub_add_inter A B
  have n := Multiset.sub_add_inter B A
  rw [this.1, zero_add] at m
  rw [this.2, zero_add, Multiset.inter_comm] at n
  exact m.symm.trans n

#print axioms cancel_map
#print axioms next_of_pow
#print axioms mismatch_neighbours
#print axioms power_spectra
end LocalSpectra
