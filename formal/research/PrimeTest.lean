import PrimeDyadic

/-! Untruncated prime sums and a sector inequality allowing different sources. -/
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory
namespace ParityPrime

def series (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime then Real.log p * k (Real.log p - t) else 0

theorem series_eq {k : ℝ → ℝ} {r T t : ℝ}
    (hr : ∀ u, k u ≠ 0 → u ≤ r) (ht : t ≤ T) :
    series k t = windowSum k ⌊exp (T+r)⌋₊ t := by
  unfold series
  rw [tsum_eq_sum (s := primesUp ⌊exp (T+r)⌋₊) (fun p hp => ?_)]
  · exact Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
  split_ifs with h
  · by_cases hz : k (Real.log p - t) = 0
    · simp [hz]
    exfalso
    have h₁ : (p:ℝ) ≤ exp (T+r) :=
      (log_le_iff_le_exp (by exact_mod_cast h.pos)).mp (by linarith [hr _ hz])
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h.pos,Nat.le_floor h₁⟩,h⟩)
  · rfl

lemma moments {k : ℝ → ℝ} (ck : Continuous k) (sk : HasCompactSupport k) :
    Integrable k ∧ Integrable (fun u => exp u * k u) ∧
      Integrable (fun u => exp (u/2) * |k u|) := by
  refine ⟨ck.integrable_of_hasCompactSupport sk,
    (continuous_exp.mul ck).integrable_of_hasCompactSupport ?_,
    (show Continuous (fun u => exp (u/2) * |k u|) by fun_prop).integrable_of_hasCompactSupport ?_⟩
  · exact HasCompactSupport.mul_left (f := exp) sk
  · exact HasCompactSupport.mul_left (f := fun u => exp (u/2)) sk.abs

theorem one_sided {k : ℝ → ℝ} (ck : Continuous k) (sk : HasCompactSupport k) (T : ℝ) :
    (∫ t in Ioc (T-log 2) T, |main k * exp t - series k t|) ≤
      11 * exp (T/2) * half k + 2 * ∫ t in Iic T, max (series k t - main k * exp t) 0 := by
  obtain ⟨r,hr⟩ := sk.bddAbove
  have h : ∀ u, k u ≠ 0 → u ≤ r := fun _ hu => hr (subset_tsupport k hu)
  obtain ⟨a,b,c⟩ := moments ck sk
  have hu := dyadic_absolute a b c (covered_by_radius (T := T) h)
  have hi : (∫ t in Ioc (T-log 2) T, |main k * exp t - series k t|) =
      ∫ t in Ioc (T-log 2) T, |gap k ⌊exp (T+r)⌋₊ t| := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [series_eq h ht.2, gap]
  have hj : (∫ t in Iic T, max (series k t - main k * exp t) 0) =
      ∫ t in Iic T, max (windowSum k ⌊exp (T+r)⌋₊ t - main k * exp t) 0 := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro t ht
    simp only [series_eq h (mem_Iic.mp ht)]
  rw [hi,hj]
  exact hu

theorem sectors {k P Q : ℝ → ℝ} (ck : Continuous k) (sk : HasCompactSupport k) (T : ℝ)
    (hp : ∀ t, 0 ≤ P t) (hq : ∀ t, 0 ≤ Q t)
    (iP : IntegrableOn P (Ioc (T-log 2) T)) (iQ : IntegrableOn Q (Iic T))
    (h : ∀ t ≤ T, P t ≤ main k * exp t - series k t + 2 * Q t) :
    (∫ t in Ioc (T-log 2) T, P t) ≤
       11 * exp (T/2) * half k + 2 * ∫ t in Iic T, Q t := by
  obtain ⟨r,hr⟩ := sk.bddAbove
  have h' : ∀ u, k u ≠ 0 → u ≤ r := fun _ hu => hr (subset_tsupport k hu)
  obtain ⟨a,b,c⟩ := moments ck sk
  apply sector_bound a b c (covered_by_radius h') hp hq iP iQ
  intro t ht
  simpa only [series_eq h' ht, gap] using h t ht

#print axioms series_eq
#print axioms one_sided
#print axioms sectors
end ParityPrime
