import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recurrence and convolution amplification. The analytic input is a
    separated-translates limit on each fixed finite coefficient list. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace ScalarAmplification

def cv (m : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range m, ∑ k ∈ range m, if i + k = j then a i * a k else 0

theorem sum_cv {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (m : ℕ) (a : ℕ → ℝ) (u : ℕ → X) :
    ∑ j ∈ range (2*m), cv m a j • u j =
      ∑ i ∈ range m, ∑ k ∈ range m, (a i * a k) • u (i+k) := by
  simp only [cv, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k hk
  have hij : i+k ∈ range (2*m) := by
    simp only [mem_range] at hi hk ⊢
    omega
  simp [ite_smul, hij]

theorem cv_eval (m : ℕ) (a : ℕ → ℝ) (z : ℝ) :
    ∑ j ∈ range (2*m), cv m a j * z ^ j =
      (∑ j ∈ range m, a j * z ^ j) ^ 2 := by
  have h := sum_cv m a (fun j => z ^ j)
  simp only [smul_eq_mul] at h
  rw [h, sq, sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [pow_add]
  ring

def alt (i : ℕ) : ℝ := (-1) ^ i

theorem alt_zero (n : ℕ) : ∑ i ∈ range (2*n), alt i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    simp [alt, pow_succ]

theorem alt_sq (n : ℕ) : ∑ i ∈ range n, (alt i) ^ 2 = n := by
  have he (i : ℕ) : (alt i)^2 = 1 := by
    unfold alt
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  simp [he]

theorem cv_zero (n : ℕ) : ∑ i ∈ range (2*(2*n)), cv (2*n) alt i = 0 := by
  simpa [alt_zero] using cv_eval (2*n) alt 1

theorem cv_lower (m : ℕ) :
    (m : ℝ)^4 ≤ (∑ i ∈ range (2*m), (cv m alt i)^2) * (2*m : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq (range (2*m)) (cv m alt) alt
  have e : ∑ j ∈ range (2*m), cv m alt j * alt j = (m : ℝ)^2 := by
    have H := cv_eval m alt (-1)
    change (∑ j ∈ range (2*m), cv m alt j * alt j) =
      (∑ j ∈ range m, alt j * alt j)^2 at H
    simpa only [← sq, alt_sq] using H
  rw [e, alt_sq] at h
  push_cast at h
  convert h using 1
  ring

theorem crush (d x y : ℝ) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, (∑ i ∈ range (2*(2*n)), (cv (2*n) alt i)^2) * d ≤
        ((2*n : ℝ) * x) * ((2*n : ℝ) * y)) : d = 0 := by
  by_contra hne
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨k,hk⟩ := exists_nat_gt (x*y/d)
  let n := k + 1
  have hn : x*y < n*d := by
    apply (div_lt_iff₀ hp).mp
    apply lt_trans hk
    dsimp [n]
    push_cast
    linarith
  have h1 := mul_le_mul_of_nonneg_right (cv_lower (2*n)) hd
  push_cast at h1
  rw [mul_right_comm] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (h n) (by positivity))
  have h3 : (0:ℝ) < n := by dsimp [n]; positivity
  have h4 := mul_lt_mul_of_pos_left hn (show (0:ℝ) < 16*n^3 by positivity)
  linarith only [h2,h4]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
abbrev Shifts (X : Type*) := ℕ → ℕ → X → X

def train (T : Shifts X) (x : X) (l : ℕ) (a : ℕ → ℝ) (m : ℕ) : X :=
  ∑ i ∈ range l, a i • T m i x

theorem train_mul (T : Shifts X) (B : X →ₗ[ℝ] X →ₗ[ℝ] X)
    (ht : ∀ m i j x y, B (T m i x) (T m j y) = T m (i+j) (B x y))
    (x y : X) (l : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    B (train T x l a m) (train T y l a m) =
      train T (B x y) (2*l) (cv l a) m := by
  unfold train
  rw [map_sum B, LinearMap.sum_apply, sum_cv]
  simp only [map_smul, LinearMap.smul_apply, map_sum, smul_smul, ht, mul_comm]

def sym (p : X → ℝ) (x : X) : ℝ := ((p x)^2 + (p (-x))^2) / 2

omit [Module ℝ X] in
theorem sym_nonneg (p : X → ℝ) (x : X) : 0 ≤ sym p x := by
  unfold sym
  positivity

theorem sym_mul (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (p q r : X → ℝ)
    (hr : ∀ x y, 0 ≤ r (B x y))
    (h : ∀ x y, r (B x y) ≤ p x * q y) (x y : X) :
    sym r (B x y) ≤ sym p x * sym q y := by
  have u (s t : X) := pow_le_pow_left₀ (hr s t) (h s t) 2
  have a := u x y
  have b := u (-x) y
  have c := u x (-y)
  have d := u (-x) (-y)
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at b c d
  unfold sym
  linarith only [a,b,c,d]

/-- Limit law extracted from the off-diagonal correlation formula. -/
def Separated (T : Shifts X) (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∀ (l : ℕ) (a : ℕ → ℝ),
    Tendsto (fun m => sym p (train T x l a m)) atTop
      (𝓝 (((∑ i ∈ range l, a i)^2 * b) +
          (∑ i ∈ range l, (a i)^2) * (sym p x - b)))

variable {T : Shifts X} {p q r : X → ℝ} {x y : X} {b c d : ℝ}

theorem Separated.alt_limit (hx : Separated T p x b) (n : ℕ) :
    Tendsto (fun m => sym p (train T x (2*n) alt m)) atTop
      (𝓝 ((2*n : ℝ) * (sym p x - b))) := by
  simpa only [alt_zero, alt_sq, Nat.cast_mul, Nat.cast_ofNat, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add] using hx (2*n) alt

theorem Separated.nonneg (hx : Separated T p x b) : 0 ≤ sym p x - b := by
  have h := ge_of_tendsto' (hx.alt_limit 1) (fun m => sym_nonneg p _)
  norm_num at h
  linarith

theorem sym_exact (B : X →ₗ[ℝ] X →ₗ[ℝ] X)
    (ht : ∀ m i j u v, B (T m i u) (T m j v) = T m (i+j) (B u v))
    (hr : ∀ u v, 0 ≤ r (B u v)) (h : ∀ u v, r (B u v) ≤ p u * q v)
    (hx : Separated T p x b) (hy : Separated T q y c)
    (hz : Separated T r (B x y) d) : sym r (B x y) = d := by
  apply sub_eq_zero.mp
  apply crush _ (sym p x - b) (sym q y - c) hz.nonneg
  intro n
  have hu := hz (2*(2*n)) (cv (2*n) alt)
  rw [cv_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hu
  refine le_of_tendsto_of_tendsto' hu ((hx.alt_limit n).mul (hy.alt_limit n)) ?_
  intro m
  rw [← train_mul T B ht]
  exact sym_mul B p q r hr h _ _

omit [Module ℝ X] in
theorem oscillation (p : X → ℝ)
    (ha : ∀ u v, p (u+v) ≤ p u + p v) (u v : X) :
    |p u - p v| ≤ Real.sqrt (2 * sym p (v-u)) := by
  have h1 : p u ≤ p (-(v-u)) + p v := by simpa using ha (-(v-u)) v
  have h2 : p v ≤ p (v-u) + p u := by simpa using ha (v-u) u
  have h3 : p (v-u) ≤ Real.sqrt (2 * sym p (v-u)) := by
    apply Real.le_sqrt_of_sq_le
    unfold sym
    linarith [sq_nonneg (p (-(v-u)))]
  have h4 : p (-(v-u)) ≤ Real.sqrt (2 * sym p (v-u)) := by
    apply Real.le_sqrt_of_sq_le
    unfold sym
    linarith [sq_nonneg (p (v-u))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Separated.return_limit (hz : Separated T r x d)
    (ht0 : ∀ m, T m 0 x = x) (he : sym r x = d) :
    Tendsto (fun m => sym r (x - T m 1 x)) atTop (𝓝 0) := by
  have h := hz.alt_limit 1
  rw [he, sub_self, mul_zero] at h
  simpa [train, sum_range_succ, alt, ht0, sub_eq_add_neg] using h

theorem recover (hz : Separated T r x d) (ht0 : ∀ m, T m 0 x = x)
    (he : sym r x = d) (ha : ∀ u v, r (u+v) ≤ r u + r v)
    (hs : r (x + x) = 2 * r x)
    (hpl : Tendsto (fun m => (r (x + T m 1 x)) ^ 2) atTop
       (𝓝 (2 * (r x)^2 + 2*d))) : (r x)^2 = d := by
  have h0 := hz.return_limit ht0 he
  have h1 : Tendsto (fun m => Real.sqrt (2 * sym r (x - T m 1 x))) atTop (𝓝 0) := by
    simpa using (h0.const_mul 2).sqrt
  have h2 : Tendsto (fun m => r (x + T m 1 x)) atTop (𝓝 (r (x+x))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun m => dist_nonneg) ?_ h1
    intro m
    simp only [Real.dist_eq]
    have h := oscillation r ha (x + T m 1 x) (x+x)
    rw [add_sub_add_left_eq_sub] at h
    exact h
  have eq := tendsto_nhds_unique (h2.pow 2) hpl
  rw [hs] at eq
  linarith

/-- Only positive homogeneity is required. -/
structure Gauge (p : X → ℝ) : Prop where
  pos : ∀ u, 0 ≤ p u
  add : ∀ u v, p (u+v) ≤ p u + p v
  scale : ∀ (a : ℝ), 0 ≤ a → ∀ u, p (a • u) = a * p u

theorem Gauge.zero (hp : Gauge p) : p 0 = 0 := by
  simpa using hp.scale 0 (by rfl) 0

theorem Gauge.double (hp : Gauge p) (u : X) : p (u+u) = 2*p u := by
  simpa only [two_smul ℝ] using hp.scale 2 (by norm_num) u

theorem Gauge.sym_scale (hp : Gauge p) (a : ℝ) (u : X) :
    sym p (a • u) = a^2 * sym p u := by
  unfold sym
  rcases le_total 0 a with h|h
  · rw [hp.scale a h, ← smul_neg, hp.scale a h]
    ring
  · have h1 := hp.scale (-a) (neg_nonneg.mpr h) u
    have h2 := hp.scale (-a) (neg_nonneg.mpr h) (-u)
    simp only [neg_smul, smul_neg, neg_neg] at h1 h2
    rw [h1, h2]
    ring

/-- Analytic input for adding the next separated translate. -/
def Increment (T : Shifts X) (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∀ (l : ℕ) (a : ℕ → ℝ),
    Tendsto (fun m => (p (train T x (l+1) a m))^2 - (p (train T x l a m))^2) atTop
      (𝓝 ((p (a l • x))^2 + 2*a l*(∑ i ∈ range l, a i)*b))

theorem train_neg (T : Shifts X) (x : X) (l : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    train T x l (fun i => -a i) m = -train T x l a m := by
  simp [train, sum_neg_distrib]

theorem Increment.separated (hi : Increment T p x b) (hp : Gauge p) :
    Separated T p x b := by
  intro l a
  induction l with
  | zero => simp [train, sym, hp.zero]
  | succ l ih =>
    have h := hi l a
    have k := hi l (fun i => -a i)
    simp only [train_neg, neg_smul, sum_neg_distrib] at k
    have e := ((h.add k).div_const 2).add ih
    convert e using 1
    · funext m
      unfold sym
      ring
    · congr 1
      rw [sum_range_succ, sum_range_succ]
      have hs := hp.sym_scale (a l) x
      unfold sym at *
      linarith only [hs]

theorem Increment.pair (hi : Increment T p x b) (ht0 : ∀ m, T m 0 x = x) :
    Tendsto (fun m => (p (x + T m 1 x))^2) atTop (𝓝 (2*(p x)^2 + 2*b)) := by
  have h := hi 1 (fun _ => 1)
  have h' := h.add_const ((p x)^2)
  simp only [train, sum_range_succ, sum_range_zero, zero_add, ht0, one_smul,
    sub_add_cancel, mul_one] at h'
  convert h' using 2
  ring

/-- The mixed limits on three individual signals and the signed product
    inequality force identity even before symmetrization. -/
theorem amplification (B : X →ₗ[ℝ] X →ₗ[ℝ] X)
    (ht0 : ∀ m, T m 0 (B x y) = B x y)
    (ht : ∀ m i j u v, B (T m i u) (T m j v) = T m (i+j) (B u v))
    (hp : Gauge p) (hq : Gauge q) (hr : Gauge r)
    (h : ∀ u v, r (B u v) ≤ p u * q v)
    (hx : Increment T p x b) (hy : Increment T q y c)
    (hz : Increment T r (B x y) d) : (r (B x y))^2 = d := by
  have hs := hz.separated hr
  have he := sym_exact B ht (fun _ _ => hr.pos _) h
    (hx.separated hp) (hy.separated hq) hs
  exact recover hs ht0 he hr.add (hr.double _) (hz.pair ht0)

end ScalarAmplification
