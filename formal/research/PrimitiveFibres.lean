import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common multiple detects mass unsupported on the first positive level. -/
noncomputable section
open MeasureTheory Filter Set
namespace PrimitiveFibres

structure Step (q : ℝ) (f : ℕ → ℝ) : Prop where
  nn (n : ℕ) : 0 < n → 0 ≤ f n
  comp (i j : ℕ) : 0 < i → 0 < j → 0 < f i → 0 < f j →
    f i * f j ≤ f (i+j) * (f j + q^i * f i)
  back (i j : ℕ) : 0 < i → 0 < j → 0 < f i → 0 < f (i+j) → 0 < f j

theorem harmonic {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : 1/c ≤ 1/a + t/b) : a*b ≤ c*(b + t*a) := by
  field_simp at e
  linarith

theorem keep {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (lo : (1-t)*a ≤ b) (co : a*b ≤ c*(b+t*a)) : (1-t)*a ≤ c := by
  apply le_of_mul_le_mul_right _ (show 0 < b + t*a by positivity)
  linarith only [co, mul_le_mul_of_nonneg_left lo (mul_nonneg ht ha.le)]

variable {q : ℝ} {f : ℕ → ℝ}

theorem multiples (h : Step q f) (hq : 0 ≤ q) (h1 : q < 1)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) : (1-q^k)*f k ≤ f (k*m) := by
  have pos : 0 < 1 - q^k := sub_pos.mpr (pow_lt_one₀ hq h1 hk.ne')
  rcases (h.nn k hk).eq_or_lt with z | fk
  · rw [← z, mul_zero]
    exact h.nn _ (Nat.mul_pos hk hm)
  induction m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | pm
    · simp only [Nat.zero_add, Nat.mul_one]
      linarith [mul_nonneg (pow_nonneg hq k) fk.le]
    have low := ih pm
    have fm := lt_of_lt_of_le (mul_pos pos fk) low
    rw [Nat.mul_succ, Nat.add_comm]
    exact keep fk fm (pow_nonneg hq _) low (h.comp k (k*m) hk (Nat.mul_pos hk pm) fk fm)

theorem back_to_one (h : Step q f) {k : ℕ} (hk : 0 < k) (fk : 0 < f k)
    (n : ℕ) (fi : 0 < f (k*n+1)) : 0 < f 1 := by
  induction n with
  | zero => simpa using fi
  | succ n ih =>
    apply ih
    apply h.back k (k*n+1) hk (Nat.succ_pos _) fk
    rw [show k+(k*n+1) = k*(n+1)+1 by ring]
    exact fi

theorem common (h : Step q f) (hq : 0 ≤ q) (h1 : q < 1)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (1-q^(k*n+1))*f (k*n+1) + (1-q^k)*(if f 1 = 0 then f k else 0) ≤ f ((k*n+1)*k) := by
  have hi := Nat.succ_pos (k*n)
  have lo := multiples h hq h1 hi hk
  by_cases e : f 1 = 0
  · rw [ite_eq_left e]
    rcases (h.nn k hk).eq_or_lt with z | fk
    · rw [← z, mul_zero, add_zero]
      exact lo
    have zi : f (k*n+1) = 0 := by
      apply le_antisymm _ (h.nn _ hi)
      exact le_of_not_gt fun fi => (back_to_one h hk fk n fi).ne e.symm
    rw [zi, mul_zero, zero_add, Nat.mul_comm (k*n+1) k]
    exact multiples h hq h1 hk hi
  · rwa [ite_eq_right e, mul_zero, add_zero]

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} {a : ℕ → V → ℝ}

def extra (a : ℕ → V → ℝ) (k : ℕ) : V → ℝ := {v | a 1 v = 0}.indicator (a k)

omit [MeasurableSpace V] in
theorem extra_apply (v : V) (k : ℕ) : extra a k v = if a 1 v = 0 then a k v else 0 := by
  simp [extra, Set.indicator]

structure System (μ : Measure V) (q : ℝ) (a : ℕ → V → ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q < 1
  meas : Measurable (a 1)
  integ (n : ℕ) : 0 < n → Integrable (a n) μ
  total (n : ℕ) : 0 < n → (∫ v, a n v ∂μ) = 1
  step : ∀ᵐ v ∂μ, Step q (fun n => a n v)

theorem extra_int (s : System μ q a) {k : ℕ} (hk : 0 < k) : Integrable (extra a k) μ :=
  (s.integ k hk).indicator (measurableSet_eq_fun s.meas measurable_const)

theorem two_totals {k : ℕ} (hk : 0 < k) (n : ℕ)
    (q0 : 0 ≤ q) (q1 : q < 1)
    (step : ∀ᵐ v ∂μ, Step q (fun j => a j v))
    (i1 : Integrable (a (k*n+1)) μ) (i2 : Integrable (extra a k) μ)
    (i3 : Integrable (a ((k*n+1)*k)) μ) :
    (1-q^k) * (∫ v, extra a k v ∂μ) ≤
       (∫ v, a ((k*n+1)*k) v ∂μ) - (1-q^(k*n+1)) * (∫ v, a (k*n+1) v ∂μ) := by
  have fa := i1.const_mul (1-q^(k*n+1))
  have fb := i2.const_mul (1-q^k)
  have h := integral_mono_ae (fa.add fb) i3 (by
    filter_upwards [step] with v hv
    simp only [Pi.add_apply, extra_apply]
    exact common hv q0 q1 hk n)
  simp only [Pi.add_apply] at h
  rw [integral_add fa fb, integral_const_mul, integral_const_mul] at h
  linarith

theorem finite_error {x y u r t ε : ℝ} (bound : t*u ≤ y - (1-r)*x)
    (hr : 0 ≤ r) (le : r ≤ 1) (he : 0 ≤ ε)
    (hx : 1-ε ≤ x) (hy : y ≤ 1+ε) : t*u ≤ r + 2*ε := by
  linarith only [bound, hy, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr le), mul_nonneg hr he]

theorem extra_bound (s : System μ q a) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (1-q^k) * (∫ v, extra a k v ∂μ) ≤ q^(k*n+1) := by
  have hi := Nat.succ_pos (k*n)
  have h := two_totals hk n s.q0 s.q1 s.step (s.integ _ hi) (extra_int s hk)
    (s.integ _ (Nat.mul_pos hi hk))
  rw [s.total _ (Nat.mul_pos hi hk), s.total _ hi] at h
  linarith

theorem extra_zero (s : System μ q a) {k : ℕ} (hk : 0 < k) :
    extra a k =ᵐ[μ] 0 := by
  have nn : 0 ≤ᵐ[μ] extra a k := by
    filter_upwards [s.step] with v hv
    rw [extra_apply, Pi.zero_apply]
    split
    · exact hv.nn k hk
    · exact le_rfl
  apply (integral_eq_zero_iff_of_nonneg_ae nn (extra_int s hk)).mp
  refine le_antisymm (le_of_not_gt ?_) (integral_nonneg_of_ae nn)
  intro h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (mul_pos (sub_pos.mpr (pow_lt_one₀ s.q0 s.q1 hk.ne')) h) s.q1
  have hi : n ≤ k*n+1 := Nat.le.step (Nat.le_mul_of_pos_left n hk)
  exact hn.not_ge ((extra_bound s hk n).trans (pow_le_pow_of_le_one s.q0 s.q1.le hi))

theorem same_support (s : System μ q a) :
    ∀ᵐ v ∂μ, ∀ k : ℕ, 0 < k → (0 < a k v ↔ 0 < a 1 v) := by
  have z : ∀ᵐ v ∂μ, ∀ k : ℕ, 0 < k → extra a k v = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : 0 < k
    · exact (extra_zero s hk).mono fun v e _ => e
    · exact ae_of_all _ fun _ h => (hk h).elim
  filter_upwards [s.step, z] with v h hz k hk
  constructor
  · intro fk
    rcases (h.nn 1 one_pos).eq_or_lt with e | ok
    · have w := hz k hk
      rw [extra_apply, ite_eq_left e.symm] at w
      exact (fk.ne' w).elim
    exact ok
  · intro f1
    have lo := multiples h s.q0 s.q1 one_pos hk
    simp only [pow_one, Nat.one_mul] at lo
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr s.q1) f1) lo

variable {G : Type*} [Group G]

/-- A positive-time support can be pulled back by a negative first point. -/
structure Angular (f : ℕ → ℝ) (S : ℕ → Set G) (F : G) (d : ℝ) : Prop where
  level (k : ℕ) : 0 < k → ((S k).Nonempty ↔ 0 < f k)
  low : d ≤ f 1
  first : d = f 1 → 0 < f 1 → S 1 = {F}
  peel (k : ℕ) : 0 < k → ∀ x ∈ S (k+1), ∀ y ∈ S 1, x*y⁻¹ ∈ S k

theorem powers {S : ℕ → Set G} {F : G} {d : ℝ} (b : Angular f S F d)
    (hs : ∀ k : ℕ, 0 < k → (0 < f k ↔ 0 < f 1))
    (eq : d = f 1) (k : ℕ) (hk : 0 < k) (x : G) :
    x ∈ S k ↔ 0 < d ∧ x = F^k := by
  by_cases pos : 0 < f 1
  · have first := b.first eq pos
    have sub (n : ℕ) (hn : 0 < n) (g : G) (hg : g ∈ S n) : g = F^n := by
      induction n generalizing g with
      | zero => exact (lt_irrefl _ hn).elim
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | pn
        · simpa [first] using hg
        have e := ih pn (g * F⁻¹) (b.peel n pn g hg F (by simp [first]))
        rw [pow_succ, ← e]
        simp
    refine ⟨fun hx => ⟨eq.symm ▸ pos, sub k hk x hx⟩, fun hx => ?_⟩
    obtain ⟨g,hg⟩ := (b.level k hk).mpr ((hs k hk).mpr pos)
    rwa [hx.2, ← sub k hk g hg]
  · constructor
    · intro hx
      exact (pos ((hs k hk).mp ((b.level k hk).mp ⟨x,hx⟩))).elim
    · intro hx
      exact (pos (eq ▸ hx.1)).elim

theorem ae_powers (s : System μ q a) {d : V → ℝ} (hd : Integrable d μ)
    (nd : (∫ v, d v ∂μ) = 1) {S : V → ℕ → Set G} {F : V → G}
    (b : ∀ᵐ v ∂μ, Angular (fun j => a j v) (S v) (F v) (d v)) :
    ∀ᵐ v ∂μ, ∀ k : ℕ, 0 < k → ∀ x : G, x ∈ S v k ↔ 0 < d v ∧ x = (F v)^k := by
  have le : d ≤ᵐ[μ] a 1 := b.mono fun _ h => h.low
  have eq := (integral_eq_iff_of_ae_le hd (s.integ 1 one_pos) le).mp
    (nd.trans (s.total 1 one_pos).symm)
  filter_upwards [b, eq, same_support s] with v hv he hs
  exact powers hv hs he

end PrimitiveFibres
