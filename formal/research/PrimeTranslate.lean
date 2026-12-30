import PrimeIntegral

/-! Exact translation of a truncated prime sum by the logarithmic parity cutoff. -/
noncomputable section
set_option autoImplicit false
open Real MeasureTheory
namespace ParityPrime

def primesUp (n : ℕ) : Finset ℕ := (Finset.Ioc 0 n).filter Nat.Prime

def windowSum (k : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primesUp n, Real.log p * k (Real.log p - t)

def covers (k : ℝ → ℝ) (n : ℕ) (T : ℝ) : Prop :=
  ∀ u, k u ≠ 0 → ⌊exp (T+u)⌋₊ ≤ n

lemma covered_by_radius {k : ℝ → ℝ} {r T : ℝ}
    (hr : ∀ u, k u ≠ 0 → u ≤ r) :
    covers k ⌊exp (T+r)⌋₊ T :=
  fun u hu => Nat.floor_mono (exp_le_exp.mpr (by linarith [hr u hu]))

lemma measure_mask {f : ℝ → ℝ} (hf : Integrable f) (T : ℝ) :
    Integrable (fun t => win T t * f t) := by
  refine hf.mono ((win_measurable T).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs (win T t), abs_of_nonneg (win_bounds T t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (win_bounds T t).2

theorem sum_integrable {k : ℝ → ℝ} (hk : Integrable k) (n : ℕ) :
    Integrable (windowSum k n) :=
  integrable_finsetSum (primesUp n) (f := fun (p : ℕ) t => Real.log p * k (Real.log p - t))
    fun _ _ => (hk.comp_sub_left _).const_mul _

lemma mass_expand {m n : ℕ} (hm : m ≤ n) :
    primeMass m = ∑ p ∈ primesUp n, Real.log p * mask m p := by
  apply Finset.sum_subset
  · intro p hp
    simp only [primesUp, Finset.mem_filter, Finset.mem_Ioc] at *
    exact ⟨⟨hp.1.1, hp.1.2.trans hm⟩, hp.2⟩
  · intro p hp h
    simp only [primesUp, Finset.mem_filter, Finset.mem_Ioc] at *
    have hlt : m < p := by exact lt_of_not_ge (fun q => h ⟨⟨hp.1.1,q⟩,hp.2⟩)
    simp [mask, Nat.div_eq_of_lt hlt, bit]

def normalTerm (k : ℝ → ℝ) (T : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  win T t * (Real.log p * k (Real.log p - t))
def shiftTerm (k : ℝ → ℝ) (T : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  normalTerm k T p (Real.log p - u)

lemma term_int {k : ℝ → ℝ} (hk : Integrable k) (T : ℝ) (p : ℕ) :
    Integrable (normalTerm k T p) :=
  measure_mask ((hk.comp_sub_left _).const_mul _) _

lemma shifted {k : ℝ → ℝ} {T : ℝ} {n : ℕ} (hc : covers k n T) :
    (fun u => ∑ p ∈ primesUp n, shiftTerm k T p u) =
      fun u => primeMass ⌊exp (T+u)⌋₊ * k u := by
  funext u
  by_cases h : k u = 0
  · simp [shiftTerm, normalTerm, h]
  rw [mass_expand (hc u h), Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (Finset.mem_filter.mp hp).2.pos
  rw [shiftTerm, normalTerm, win_mask hp', sub_sub_cancel]
  ring

theorem shifted_integrable {k : ℝ → ℝ} {T : ℝ} {n : ℕ} (hc : covers k n T)
    (hk : Integrable k) : Integrable (fun u => primeMass ⌊exp (T+u)⌋₊ * k u) := by
  rw [← shifted hc]
  exact integrable_finsetSum _ (f := shiftTerm k T) fun p _ =>
    (term_int hk T p).comp_sub_left _

theorem win_sum {k : ℝ → ℝ} {T : ℝ} {n : ℕ} (hc : covers k n T) (hk : Integrable k) :
    (∫ t, win T t * windowSum k n t) = ∫ u, primeMass ⌊exp (T+u)⌋₊ * k u := by
  have e : (fun t => win T t * windowSum k n t) =
      (fun t => ∑ p ∈ primesUp n, normalTerm k T p t) := by
    funext t
    exact Finset.mul_sum _ _ _
  rw [e, ← shifted hc, integral_finsetSum _ (f := normalTerm k T) (fun p _ => term_int hk T p),
      integral_finsetSum _ (f := shiftTerm k T) (fun p _ => (term_int hk T p).comp_sub_left _)]
  exact Finset.sum_congr rfl fun p _ =>
    (integral_sub_left_eq_self (normalTerm k T p) volume (Real.log p)).symm

#print axioms mass_expand
#print axioms covered_by_radius
#print axioms win_sum
end ParityPrime
