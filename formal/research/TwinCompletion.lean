import TwinPair
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
Symmetry of the exact order of a zero of a completion, with arbitrary
holomorphic nonvanishing local factors removed inside the strip.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Complex Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace TwinZeros

def Strip (r : ℝ) (z : ℂ) := r - 1 < 2 * z.re ∧ 2 * z.re < r + 1

theorem mirror_strip {r : ℝ} {z : ℂ} (hz : Strip r z) : Strip r (mirror r z) := by
  unfold Strip at *
  rw [mirror_re]
  constructor <;> linarith

def Symmetric (r : ℝ) (f : ℂ → ℂ) (η : ℂ) := ∀ z, f z = η * conj (f (mirror r z))

variable {r : ℝ} {f L : ℂ → ℂ} {η z : ℂ}

theorem Symmetric.derivative (h : Symmetric r f η) (hf : Differentiable ℂ f) :
    Symmetric r (deriv f) (-η) := by
  intro w
  have hd : HasDerivAt (fun u : ℂ => f ((r:ℂ) - u))
      (deriv f ((r:ℂ) - conj w) * -1) (conj w) := by
    simpa [Function.comp_def] using! (hf ((r:ℂ) - conj w)).hasDerivAt.comp (conj w)
      ((hasDerivAt_id' (conj w)).const_sub (r:ℂ))
  have hconj := hd.conj_conj.const_mul η
  simp only [Complex.conj_conj] at hconj
  have eq : f = (fun x => η * conj (f ((r:ℂ) - conj x))) := funext h
  calc
    deriv f w = deriv (fun x => η * conj (f ((r:ℂ) - conj x))) w :=
      congrArg (fun g : ℂ → ℂ => deriv g w) eq
    _ = _ := by
      simpa [Function.comp_def, mirror] using! hconj.deriv

theorem Symmetric.flip_order (h : Symmetric r f η) (he : η ≠ 0)
    (hf : Differentiable ℂ f) (m : ℕ) (hm : analyticOrderAt f z = (m:ℕ∞)) :
    analyticOrderAt f (mirror r z) = (m:ℕ∞) := by
  induction m generalizing f η with
  | zero =>
    rw [Nat.cast_zero, (hf.analyticAt _).analyticOrderAt_eq_zero] at hm ⊢
    intro ha
    exact hm (by rw [h z, ha, map_zero, mul_zero])
  | succ m ih =>
    have h0 : f z = 0 := by
      by_contra contra
      have eq := (hf.analyticAt z).analyticOrderAt_eq_zero.mpr contra
      rw [eq] at hm
      exact (show 0 < ((m.succ:ℕ):ℕ∞) by positivity).ne hm
    have h1 : f (mirror r z) = 0 := by
      rw [h (mirror r z), mirror_mirror, h0, map_zero, mul_zero]
    have a : Differentiable ℂ (deriv f) := fun w => (hf.analyticAt w).deriv.differentiableAt
    have b : analyticOrderAt (deriv f) z = (m:ℕ∞) :=
      analyticOrderAt_deriv_of_pos (hf.analyticAt z) (by simpa using hm)
    have c := ih (h.derivative hf) (neg_ne_zero.mpr he) a b
    have t := (hf.analyticAt (mirror r z)).analyticOrderAt_deriv_add_one
    simpa [h1, c] using t.symm

structure Completion (r : ℝ) (f L : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  nontrivial : f ≠ 0
  symmetry : ∃ η : ℂ, η ≠ 0 ∧ Symmetric r f η
  regular : ∀ w, Strip r w → AnalyticAt ℂ L w ∧
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P w ∧ P w ≠ 0 ∧ f =ᶠ[𝓝 w] P * L

theorem Completion.order (h : Completion r f L) (hz : Strip r z) :
    analyticOrderAt f z = analyticOrderAt L z := by
  obtain ⟨hl, P, hp, pn, eq⟩ := h.regular z hz
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul hp hl,
    hp.analyticOrderAt_eq_zero.mpr pn, zero_add]

theorem Completion.orders (h : Completion r f L) (hz : Strip r z) (zero : f z = 0) :
    ∃ k : ℕ, analyticOrderAt L z = (k:ℕ∞)+1 ∧
      analyticOrderAt L (mirror r z) = (k:ℕ∞)+1 := by
  obtain ⟨η, hn, s⟩ := h.symmetry
  have nt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    exact h.nontrivial ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z h.entire.analyticAt).mp ht)
  have ne : analyticOrderAt f z ≠ 0 :=
    fun h0 => (h.entire.analyticAt z).analyticOrderAt_eq_zero.mp h0 zero
  obtain ⟨m, ord⟩ : ∃ m : ℕ, analyticOrderAt f z = (m:ℕ∞) :=
    ⟨_, (ENat.natCast_toNat nt).symm⟩
  cases m with
  | zero => exact (ne (by simpa using ord)).elim
  | succ k =>
    have q := s.flip_order hn h.entire (k+1) ord
    rw [← h.order hz, ← h.order (mirror_strip hz)]
    exact ⟨k, by simpa using ord, by simpa using q⟩

#print axioms Symmetric.flip_order
#print axioms Completion.orders
end TwinZeros
