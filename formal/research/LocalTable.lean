import SeparateCoeffs

/-! Polynomial recovery from a product of expansions plus an arbitrary
    filler whose positive terms occur above the cutoff. -/

set_option autoImplicit false
open Finset Polynomial
namespace LocalSpectra
variable {R ι : Type*} [CommRing R]

lemma erase_filler {N : ℕ} {P Q V W : R[X]} (h : P * V = Q * W)
    (v : Agree N V 1) (w : Agree N W 1) : Agree N P Q := by
  intro i hi
  have l := (Agree.mul (P := P) (P' := P) (fun _ _ => rfl) v) i hi
  have r := (Agree.mul (P := Q) (P' := Q) (fun _ _ => rfl) w) i hi
  rw [mul_one, h] at l
  rw [mul_one] at r
  exact l.symm.trans r

lemma unit_expand {n : ℕ} {P : R[X]} (h : 0 < n) (u : P.coeff 0 = 1) :
    (expand R n P).coeff 0 = 1 := by
  simp [coeff_expand h,u]

lemma large_filler {n N : ℕ} {P : R[X]} (h : N < n) (u : P.coeff 0 = 1) :
    Agree N (expand R n P) 1 := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with e | l
  · subst k
    simp [unit_expand (by omega : 0 < n) u]
  · have a : ¬ n ∣ k := fun d => (Nat.le_of_dvd l d).not_gt (by omega)
    simp [coeff_expand (by omega : 0 < n),a,coeff_one,l.ne']

lemma index_of_ne {n i d : ℕ} {P Q : R[X]}
    (hn : 0 < n) (u : P.coeff 0 = Q.coeff 0)
    (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d)
    (h : (expand R n P).coeff i ≠ (expand R n Q).coeff i) :
    ∃ k, 0 < k ∧ k ≤ d ∧ i = k * n := by
  rw [coeff_expand hn, coeff_expand hn] at h
  by_cases hi : n ∣ i
  · simp only [ite_eq_left hi] at h
    refine ⟨i/n,?_,?_,(Nat.div_mul_cancel hi).symm⟩
    · by_contra! he
      exact h (by rw [Nat.eq_zero_of_le_zero he, u])
    · by_contra! he
      exact h (by rw [coeff_eq_zero_of_natDegree_lt (p.trans_lt he),
        coeff_eq_zero_of_natDegree_lt (q.trans_lt he)])
  · simp [hi] at h

theorem read_table {s : Finset ι} {P Q : ι → R[X]} {w : ι → ℕ} {N d : ℕ} {V W : R[X]}
    (pos : ∀ i ∈ s, 0 < w i) (wide : ∀ i ∈ s, d * w i ≤ N)
    (u : ∀ i ∈ s, (P i).coeff 0 = 1) (v : ∀ i ∈ s, (Q i).coeff 0 = 1)
    (p : ∀ i ∈ s, (P i).natDegree ≤ d) (q : ∀ i ∈ s, (Q i).natDegree ≤ d)
    (distinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, 0 < a → a ≤ d →
      ∀ b, 0 < b → b ≤ d → a * w i ≠ b * w j)
    (fv : Agree N V 1) (fw : Agree N W 1)
    (product_eq : (∏ i ∈ s, expand R (w i) (P i)) * V =
      (∏ i ∈ s, expand R (w i) (Q i)) * W) : ∀ i ∈ s, P i = Q i := by
  have tot := erase_filler product_eq fv fw
  have cj i hi := (u i hi).trans (v i hi).symm
  have one := fun i hi => unit_expand (pos i hi) (u i hi)
  have each := distinguish one (Q := fun i => expand R (w i) (Q i)) (N := N)
    (fun i hi j hj ne k _ => by
      by_cases h : (expand R (w i) (P i)).coeff k = (expand R (w i) (Q i)).coeff k
      · exact Or.inl h
      · right
        by_contra h'
        obtain ⟨a,ha,la,e⟩ := index_of_ne (pos i hi) (cj i hi) (p i hi) (q i hi) h
        obtain ⟨b,hb,lb,e'⟩ := index_of_ne (pos j hj) (cj j hj) (p j hj) (q j hj) h'
        exact distinct i hi j hj ne a ha la b hb lb (e.symm.trans e')) tot
  intro i hi
  ext k
  by_cases hk : k ≤ d
  · have le := (Nat.mul_le_mul_right (w i) hk).trans (wide i hi)
    simpa only [coeff_expand_mul (pos i hi)] using each i hi (k * w i) le
  · rw [coeff_eq_zero_of_natDegree_lt ((p i hi).trans_lt (lt_of_not_ge hk)),
        coeff_eq_zero_of_natDegree_lt ((q i hi).trans_lt (lt_of_not_ge hk))]

#print axioms erase_filler
#print axioms large_filler
#print axioms index_of_ne
#print axioms read_table
end LocalSpectra
