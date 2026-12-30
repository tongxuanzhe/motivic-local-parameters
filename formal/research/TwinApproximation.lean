import TwinPolarization

/-!
Approximate bounded linear combinations. Lists keep the outer coefficients
and their number separate from any coefficients internal to a generator.
The negligible sequences are parameters of the theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
noncomputable section
namespace TwinZeros

def budget (k i : ℕ) : ℝ := ((i:ℝ)+2)^k

theorem base_ge (i : ℕ) : 2 ≤ (i:ℝ)+2 := by simp
theorem budget_pos (k i : ℕ) : 0 < budget k i := by unfold budget; positivity
theorem budget_ge (k i : ℕ) : 1 ≤ budget k i :=
  one_le_pow₀ (by linarith [base_ge i])

theorem twice_le (k i : ℕ) :
    budget k i + budget k i ≤ budget (k+1) i := by
  rw [show budget (k+1) i = budget k i * ((i:ℝ)+2) by simp [budget, pow_succ]]
  nlinarith [budget_pos k i, base_ge i]

theorem budget_mono {k l : ℕ} (h : k ≤ l) (i : ℕ) : budget k i ≤ budget l i :=
  pow_le_pow_right₀ (by linarith [base_ge i]) h

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A]

structure Errors (A : Type*) [CommRing A] [Algebra ℝ A] where
  small : (ℕ → A) → Prop
  add {f g} : small f → small g → small (fun i => f i + g i)
  shrink {f : ℕ → A} {t : ℕ → ℝ} :
    (∀ i, 0 ≤ t i ∧ t i ≤ 1) → small f → small (fun i => t i • f i)

def evalList (l : List (ℂ × A)) : A := (l.map (fun p => p.1 • p.2)).sum

def Express (b : ℝ) (S : Set A) (x : A) : Prop :=
  ∃ l : List (ℂ × A), (l.length:ℝ) ≤ b ∧
    (∀ p ∈ l, ‖p.1‖ ≤ b ∧ p.2 ∈ S) ∧ evalList l = x

namespace Express
variable {b c : ℝ} {S T : Set A} {x y : A}

theorem mono (h : Express b S x) (hbc : b ≤ c) (hST : S ⊆ T) : Express c T x := by
  obtain ⟨l, hl, he, hx⟩ := h
  exact ⟨l, hl.trans hbc, fun p hp => ⟨(he p hp).1.trans hbc, hST (he p hp).2⟩, hx⟩

theorem add (h : Express b S x) (h' : Express b S y) (hb : 0 ≤ b) :
    Express (b+b) S (x+y) := by
  obtain ⟨l, hl, he, rfl⟩ := h
  obtain ⟨m, hm, hf, rfl⟩ := h'
  refine ⟨l++m, ?_, ?_, ?_⟩
  · simpa using add_le_add hl hm
  · intro p hp
    have hv := (List.mem_append.mp hp).elim (he p) (hf p)
    exact ⟨hv.1.trans (le_add_of_nonneg_right hb), hv.2⟩
  · simp [evalList]

theorem map (h : Express b S x) (f : A →ₗ[ℂ] A) (hh : ∀ a ∈ S, f a ∈ T) :
    Express b T (f x) := by
  obtain ⟨l, hl, he, rfl⟩ := h
  refine ⟨l.map (fun p => (p.1, f p.2)), by simpa, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(he q hq).1, hh _ (he q hq).2⟩
  · simp [evalList, map_list_sum, List.map_map, Function.comp_def]

end Express

def Within (E : Errors A) (k : ℕ) (S : ℕ → Set A) (x : ℕ → A) : Prop :=
  ∃ y : ℕ → A, (∀ i, Express (budget k i) (S i) (y i)) ∧ E.small (fun i => x i - y i)

namespace Within
variable {E : Errors A} {k l : ℕ} {S T : ℕ → Set A} {x y : ℕ → A}

theorem mono (h : Within E k S x) (hkl : k ≤ l) (hST : ∀ i, S i ⊆ T i) :
    Within E l T x := by
  obtain ⟨u, e, v⟩ := h
  exact ⟨u, fun i => (e i).mono (budget_mono hkl i) (hST i), v⟩

theorem add (h : Within E k S x) (h' : Within E k S y) :
    Within E (k+1) S (fun i => x i + y i) := by
  obtain ⟨u, e, v⟩ := h
  obtain ⟨u', e', v'⟩ := h'
  refine ⟨fun i => u i + u' i, fun i =>
    ((e i).add (e' i) (budget_pos _ _).le).mono (twice_le _ _) Set.Subset.rfl, ?_⟩
  simpa only [add_sub_add_comm] using E.add v v'

theorem map (h : Within E k S x) (f : ℕ → A →ₗ[ℂ] A)
    (he : ∀ z : ℕ → A, E.small z → E.small (fun i => f i (z i)))
    (hf : ∀ i, ∀ a ∈ S i, f i a ∈ T i) : Within E k T (fun i => f i (x i)) := by
  obtain ⟨u, e, v⟩ := h
  refine ⟨fun i => f i (u i), fun i => (e i).map _ (hf i), ?_⟩
  simpa only [map_sub] using he _ v

theorem scale (h : Within E k S x) (t : ℕ → ℝ)
    (he : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (hf : ∀ i, ∀ a ∈ S i, t i • a ∈ T i) :
    Within E k T (fun i => t i • x i) := by
  let L (i : ℕ) : A →ₗ[ℂ] A :=
    { toFun := fun x => t i • x
      map_add' := fun x y => by simp only [Algebra.smul_def, mul_add]
      map_smul' := fun c x => by simp only [RingHom.id_apply, Algebra.smul_def]; ring }
  exact h.map L (fun _ hz => E.shrink he hz) hf

theorem left (h : Within E k S x) (a : ℕ → A)
    (he : ∀ z : ℕ → A, E.small z → E.small (fun i => a i * z i)) :
    Within E k (fun i => (a i * ·) '' S i) (fun i => a i * x i) := by
  apply h.map (fun i => LinearMap.mulLeft ℂ (a i))
  · intro z hz
    simpa using he z hz
  · intro i b hb
    exact ⟨b, hb, rfl⟩

end Within

#print axioms Within.add
#print axioms Within.scale
#print axioms Within.left
end TwinZeros
