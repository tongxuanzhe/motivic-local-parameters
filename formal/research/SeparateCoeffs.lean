import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith

/-! Recover a family of polynomials with unit constant terms by separating
    potential coefficient differences, without taking logarithms. -/

set_option autoImplicit false
open Finset Polynomial
namespace LocalSpectra
variable {R ι : Type*} [CommRing R]

def Agree (n : ℕ) (P Q : R[X]) : Prop :=
  ∀ i ≤ n, P.coeff i = Q.coeff i

lemma Agree.mul {n : ℕ} {P Q P' Q' : R[X]} (hp : Agree n P P') (hq : Agree n Q Q') :
    Agree n (P * Q) (P' * Q') := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have he : a + b = i := Finset.mem_antidiagonal.mp h
  exact congrArg₂ (· * ·) (hp a (by omega)) (hq b (by omega))

lemma agree_prod {s : Finset ι} {n : ℕ} {P Q : ι → R[X]}
    (h : ∀ i ∈ s, Agree n (P i) (Q i)) :
    Agree n (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Agree]
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma cancel_coeff {n : ℕ} {P Q V : R[X]} (c : V.coeff 0 = 1)
    (low : ∀ k < n, P.coeff k = Q.coeff k)
    (e : (P * V).coeff n = (Q * V).coeff n) :
    P.coeff n = Q.coeff n := by
  have l : ((P - Q) * V).coeff n = 0 := by
    rw [sub_mul, coeff_sub, e, sub_self]
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)] at l
  · simpa [c, coeff_sub, sub_eq_zero] using l
  · rintro ⟨i,j⟩ h hn
    have hi : i + j = n := Finset.mem_antidiagonal.mp h
    have lt : i < n := by
      by_contra! h'
      exact hn (Prod.ext (show i = n by omega) (show j = 0 by omega))
    simp [coeff_sub, low _ lt]

lemma prod_coeff_zero {s : Finset ι} {P : ι → R[X]}
    (h : ∀ i ∈ s, (P i).coeff 0 = 1) : (∏ i ∈ s, P i).coeff 0 = 1 := by
  change Polynomial.constantCoeff (∏ i ∈ s, P i) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun i hi => h i hi

theorem distinguish {s : Finset ι} {P Q : ι → R[X]} {N : ℕ}
    (one : ∀ i ∈ s, (P i).coeff 0 = 1)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n ≤ N,
      (P i).coeff n = (Q i).coeff n ∨ (P j).coeff n = (Q j).coeff n)
    (tot : Agree N (∏ i ∈ s, P i) (∏ i ∈ s, Q i)) :
    ∀ i ∈ s, Agree N (P i) (Q i) := by
  classical
  suffices hj : ∀ n ≤ N, ∀ i ∈ s, (P i).coeff n = (Q i).coeff n from
    fun i hi n hn => hj n hn i hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i hi
    by_contra hne
    have other : Agree n (∏ j ∈ s.erase i, P j) (∏ j ∈ s.erase i, Q j) := by
      refine agree_prod fun j hj k hk => ?_
      obtain ⟨hji, hjs⟩ := mem_erase.mp hj
      obtain lt | rfl := lt_or_eq_of_le hk
      · exact ih k lt (le_trans hk hn) j hjs
      · exact (sep i hi j hjs hji.symm k hn).resolve_left hne
    have eq := tot n hn
    rw [← mul_prod_erase s P hi, ← mul_prod_erase s Q hi] at eq
    apply hne
    refine cancel_coeff (V := ∏ j ∈ s.erase i, P j)
      (prod_coeff_zero fun j hj => one j (mem_of_mem_erase hj))
      (fun k hk => ih k hk (by omega) i hi) ?_
    exact eq.trans ((Agree.mul (P := Q i) (P' := Q i) (fun _ _ => rfl) other) n le_rfl).symm

#print axioms agree_prod
#print axioms cancel_coeff
#print axioms distinguish
end LocalSpectra
