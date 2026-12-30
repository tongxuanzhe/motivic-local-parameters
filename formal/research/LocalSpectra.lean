import EulerSpectra
import Mathlib.Data.Nat.Prime.Basic

/-! Combine polynomial recovery and the support estimate. The local
    Euler data are multisets of nonzero eigenvalues in a field. -/
set_option autoImplicit false
open Finset Polynomial
noncomputable section
namespace LocalSpectra

lemma prime_indices {x y b c d k l : ℕ} (hb : b.Prime) (hc : c.Prime)
    (ne : b ≠ c) (hx : 0 < x) (large : d * x < c)
    (hk : 0 < k) (lk : k ≤ d) :
    k * (x * b) ≠ l * (y * c) := by
  intro e
  have hd : c ∣ (k * x) * b := by
    rw [mul_assoc,e,← mul_assoc]
    exact dvd_mul_left _ _
  rcases hc.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (Nat.mul_pos hk hx) h).not_gt
      ((Nat.mul_le_mul_right x lk).trans_lt large)
  · exact ne ((hb.dvd_iff_eq hc.ne_one).mp h)

variable {K ι τ : Type*} [Field K] [DecidableEq ι]

def tests (s : Finset τ) (i : ι) (row : τ → ι) (b : τ → ℕ) :=
  (s.filter (fun j => row j = i)).image b

def entry (A : ι → Multiset Kˣ) (row : τ → ι) (b : τ → ℕ) (j : τ) : K[X] :=
  euler ((A (row j)).map (· ^ b j))

def packed (s : Finset τ) (A : ι → Multiset Kˣ) (row : τ → ι)
    (a : ι → ℕ) (b : τ → ℕ) (V : K[X]) : K[X] :=
  (∏ j ∈ s, expand K (a (row j) * b j) (entry A row b j)) * V

theorem recover_local_spectra {s : Finset τ} {A B : ι → Multiset Kˣ}
    {row : τ → ι} {a : ι → ℕ} {b : τ → ℕ} {V W : K[X]} {N d : ℕ}
    (rankA : ∀ i, (A i).card ≤ d) (rankB : ∀ i, (B i).card ≤ d)
    (pos : ∀ i, 0 < a i) (prime : ∀ j ∈ s, (b j).Prime)
    (distinct : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → b j ≠ b k)
    (large : ∀ i, ∀ j ∈ s, d * a i < b j)
    (wide : ∀ j ∈ s, d * (a (row j) * b j) ≤ N)
    (many : ∀ i, 2 * d < 2 ^ (tests s i row b).card)
    (fv : Agree N V 1) (fw : Agree N W 1)
    (h : packed s A row a b V = packed s B row a b W) : A = B := by
  classical
  have dA (j : τ) : (entry A row b j).natDegree ≤ d :=
    (degree_le _).trans (by simpa only [Multiset.card_map] using rankA (row j))
  have dB (j : τ) : (entry B row b j).natDegree ≤ d :=
    (degree_le _).trans (by simpa only [Multiset.card_map] using rankB (row j))
  have eq : ∀ j ∈ s, entry A row b j = entry B row b j :=
    read_table (P := entry A row b) (Q := entry B row b) (w := fun j => a (row j) * b j)
      (fun j hj => Nat.mul_pos (pos _) (prime j hj).pos) wide
      (fun j _ => euler_unit _) (fun j _ => euler_unit _) (fun j _ => dA j) (fun j _ => dB j)
      (fun j hj k hk ne _ hp hl _ _ _ =>
        prime_indices (prime j hj) (prime k hk) (distinct j hj k hk ne)
          (pos _) (large _ k hk) hp hl) fv fw h
  funext i
  have pr : ∀ n ∈ tests s i row b, n.Prime := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact prime j (mem_filter.mp hj).1
  refine power_spectra (E := tests s i row b)
    (fun x hx y hy => (Nat.coprime_primes (pr x hx) (pr y hy)).mpr) ?_
    ((Nat.add_le_add (rankA i) (rankB i)).trans_lt (by simpa [two_mul] using many i))
  intro n hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  obtain ⟨js,rfl⟩ := mem_filter.mp hj
  exact euler_injective (eq j js)

#print axioms prime_indices
#print axioms recover_local_spectra
end LocalSpectra
