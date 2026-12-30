import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Harmonic rescaling for submodular costs. The profiles in this file are in
    the squared variable. No positivity of the cost itself is assumed. -/
noncomputable section
namespace HarmonicSort
variable {Ω : Type*}
abbrev Profile (Ω : Type*) := Ω → ℝ

/-- An insertion network whose comparisons are independent of the evaluation point. -/
def push (a : Profile Ω) : List (Profile Ω) → List (Profile Ω)
  | [] => [a]
  | b :: L => (a ⊔ b) :: push (a ⊓ b) L

def network : List (Profile Ω) → List (Profile Ω)
  | [] => []
  | a :: L => push a (network L)

def hits (x : Ω) (t : ℝ) : List (Profile Ω) → ℕ
  | [] => 0
  | a :: L => (if t ≤ a x then 1 else 0) + hits x t L

def ordered : List (Profile Ω) → Prop
  | [] => True
  | a :: L => (∀ b ∈ L, b ≤ a) ∧ ordered L

def atRank : List (Profile Ω) → ℕ → Profile Ω
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: L, k+1 => atRank L k

theorem atRank_mem {L : List (Profile Ω)} {k : ℕ} (h : k < L.length) : atRank L k ∈ L := by
  induction L generalizing k with
  | nil => simp at h
  | cons a L ih =>
    cases k with
    | zero => simp [atRank]
    | succ k => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ h))

theorem push_bdd {a u : Profile Ω} {L : List (Profile Ω)} (ha : a ≤ u)
    (h : ∀ b ∈ L, b ≤ u) : ∀ b ∈ push a L, b ≤ u := by
  induction L generalizing a with
  | nil => simpa [push]
  | cons b L ih =>
    simp only [List.forall_mem_cons] at h
    rw [push, List.forall_mem_cons]
    exact ⟨sup_le ha h.1, ih (inf_le_left.trans ha) h.2⟩

theorem push_ordered {L : List (Profile Ω)} (h : ordered L) (a : Profile Ω) :
    ordered (push a L) := by
  induction L generalizing a with
  | nil => simp [push, ordered]
  | cons b L ih =>
    rw [ordered] at h
    rw [push, ordered]
    exact ⟨push_bdd (inf_le_left.trans le_sup_left)
      (fun c hc => (h.1 c hc).trans le_sup_right), ih h.2 _⟩

theorem network_ordered (L : List (Profile Ω)) : ordered (network L) := by
  induction L with
  | nil => trivial
  | cons a L ih => exact push_ordered ih _

@[simp] theorem length_push (a : Profile Ω) (L : List (Profile Ω)) :
    (push a L).length = L.length + 1 := by
  induction L generalizing a <;> simp_all [push]

@[simp] theorem length_network (L : List (Profile Ω)) :
    (network L).length = L.length := by
  induction L <;> simp_all [network]

theorem hits_push (x : Ω) (t : ℝ) (a : Profile Ω) (L : List (Profile Ω)) :
    hits x t (push a L) = hits x t (a :: L) := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    rw [push, hits, ih]
    simp only [hits, Pi.sup_apply, Pi.inf_apply, le_sup_iff, le_inf_iff]
    by_cases h : t ≤ a x <;> by_cases k : t ≤ b x <;> simp [h,k]

@[simp] theorem hits_network (x : Ω) (t : ℝ) (L : List (Profile Ω)) :
    hits x t (network L) = hits x t L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [network, hits_push, hits, ih, hits]

theorem atRank_iff (x : Ω) (t : ℝ) {L : List (Profile Ω)} (h : ordered L)
    {k : ℕ} (hk : k < L.length) : t ≤ atRank L k x ↔ k < hits x t L := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    rw [ordered] at h
    by_cases p : t ≤ a x
    · cases k with
      | zero => simp [atRank, hits, p]
      | succ k =>
        rw [atRank, ih h.2 (Nat.lt_of_succ_lt_succ hk), hits, ite_eq_left p]
        omega
    · have z : ∀ (M : List (Profile Ω)), (∀ b ∈ M, b ≤ a) → hits x t M = 0 := by
        intro M
        induction M with
        | nil => intro; rfl
        | cons b M im =>
          intro g
          rw [List.forall_mem_cons] at g
          have q : ¬t ≤ b x := fun u => p (u.trans (g.1 x))
          rw [hits, ite_eq_right q, im g.2, zero_add]
      have q : ¬t ≤ atRank (a :: L) k x := by
        intro d
        have m := atRank_mem hk
        rw [List.mem_cons] at m
        exact p (d.trans ((show atRank (a :: L) k ≤ a from
          m.elim (fun e => e.le) (h.1 _)) x))
      simp [q, hits, p, z L h.1]


def scale (r : ℝ) (a : Profile Ω) : Profile Ω := fun x => r * a x

def column (a : Profile Ω) : ℕ → List (Profile Ω)
  | 0 => []
  | n+1 => scale ((n:ℝ)+1)⁻¹ a :: column a n

@[simp] theorem length_column (a : Profile Ω) (n : ℕ) : (column a n).length = n := by
  induction n <;> simp_all [column]

@[simp] theorem hits_append (x : Ω) (t : ℝ) (L M : List (Profile Ω)) :
    hits x t (L ++ M) = hits x t L + hits x t M := by
  induction L with
  | nil => simp [hits]
  | cons a L ih => rw [List.cons_append, hits, ih, hits, add_assoc]

theorem count_column (x : Ω) (t : ℝ) {a : Profile Ω} (ha : 0 ≤ a x) (_ht : 0 < t)
    (n : ℕ) :
    let k := hits x t (column a n)
    k ≤ n ∧ (k:ℝ) * t ≤ a x ∧ (k < n → a x < ((k:ℝ)+1) * t) := by
  induction n with
  | zero => simp [column, hits, ha]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [column, hits]
    have eq : t ≤ scale ((n : ℝ)+1)⁻¹ a x ↔ ((n:ℝ)+1)*t ≤ a x := by
      rw [scale, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    rcases ih with ⟨p, q, z⟩
    by_cases e : ((n:ℝ)+1)*t ≤ a x
    · rw [ite_eq_left (eq.mpr e)]
      have g : hits x t (column a n) = n := by
        by_contra ne
        have d := z (lt_of_le_of_ne p ne)
        have l : (hits x t (column a n) : ℝ) ≤ (n:ℝ) := by exact_mod_cast p
        nlinarith
      rw [g, Nat.add_comm]
      exact ⟨le_rfl, by push_cast; exact e, fun h => (lt_irrefl _ h).elim⟩
    · rw [ite_eq_right (mt eq.mp e), zero_add]
      refine ⟨by omega, q, fun _ => ?_⟩
      obtain l|l := p.eq_or_lt
      · rw [l]; exact lt_of_not_ge e
      exact z l

def pairNet (a b : Profile Ω) (n : ℕ) := network (column a n ++ column b n)

@[simp] theorem length_pairNet (a b : Profile Ω) (n : ℕ) :
    (pairNet a b n).length = n + n := by simp [pairNet]

theorem bound_above {a b : Profile Ω} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n k : ℕ} (hk : k < n+n) : scale ((k:ℝ)+1) (atRank (pairNet a b n) k) ≤ a + b := by
  intro x
  let t := atRank (pairNet a b n) k x
  change ((k:ℝ)+1)*t ≤ a x + b x
  obtain e|e := le_or_gt t 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) e).trans (add_nonneg (ha x) (hb x))
  have cnt := (atRank_iff x t (network_ordered (column a n ++ column b n))
    (k := k) (by simpa using hk)).mp le_rfl
  rw [hits_network, hits_append] at cnt
  have l : (k:ℝ)+1 ≤ (hits x t (column a n):ℝ) + hits x t (column b n) := by
    exact_mod_cast cnt
  refine (mul_le_mul_of_nonneg_right l e.le).trans ?_
  rw [add_mul]
  exact add_le_add (count_column x t (ha x) e n).2.1 (count_column x t (hb x) e n).2.1

theorem bound_below {a b : Profile Ω} (ha : 0 ≤ a) (hb : 0 ≤ b) {n k : ℕ} (hk : k < n) :
    a + b ≤ scale ((k:ℝ)+2) (atRank (pairNet a b n) k) := by
  intro x
  let t := (a x + b x) / ((k:ℝ) + 2)
  have aux : ∀ r : ℝ, r ≤ 0 → ∀ m, hits x r (column a m) = m := by
    intro r hr m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [column, hits, ite_eq_left (hr.trans (show 0 ≤ scale ((m:ℝ)+1)⁻¹ a x from
        mul_nonneg (by positivity) (ha x))), ih, Nat.add_comm]
  change a x + b x ≤ ((k:ℝ)+2) * atRank (pairNet a b n) k x
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  change t ≤ _
  rw [pairNet, atRank_iff x t (network_ordered _) (by simp; omega), hits_network, hits_append]
  obtain e|e := le_or_gt t 0
  · rw [aux t e n]; omega
  by_contra! h
  have l₁ := (count_column x t (ha x) e n).2.2 (by omega)
  have l₂ := (count_column x t (hb x) e n).2.2 (by omega)
  have l₃ : (hits x t (column a n):ℝ) + hits x t (column b n) ≤ (k:ℝ) := by exact_mod_cast h
  have l₄ : ((k:ℝ)+2)*t = a x + b x := mul_div_cancel₀ _ (by positivity)
  nlinarith


def total (q : Profile Ω → ℝ) : List (Profile Ω) → ℝ
  | [] => 0
  | a :: L => q a + total q L

theorem total_append (q : Profile Ω → ℝ) (L M : List (Profile Ω)) :
    total q (L ++ M) = total q L + total q M := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp [total, ih, add_assoc]

theorem total_eq (q : Profile Ω → ℝ) (L : List (Profile Ω)) :
    total q L = ∑ k ∈ Finset.range L.length, q (atRank L k) := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    rw [total, ih, List.length_cons, Finset.sum_range_succ']
    simp only [atRank, add_comm]

def harmonic (n : ℕ) := ∑ k ∈ Finset.range n, ((k:ℝ)+1)⁻¹

structure Cost (Ω : Type*) where
  good : Profile Ω → Prop
  q : Profile Ω → ℝ
  nonneg {a} : good a → 0 ≤ a
  dilate {a} : good a → ∀ r, 0 < r → good (scale r a) ∧ q (scale r a) = r * q a
  compare {a b} : good a → good b → good (a ⊔ b) ∧ good (a ⊓ b) ∧
    q (a ⊔ b) + q (a ⊓ b) ≤ q a + q b
  bounded {a b} : good a → good b → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u, good u → u ≤ a + b → -C ≤ q u

namespace Cost
variable (F : Cost Ω)

def ok (L : List (Profile Ω)) := ∀ a ∈ L, F.good a

theorem push_cost {a : Profile Ω} {L : List (Profile Ω)} (ha : F.good a) (h : F.ok L) :
    F.ok (push a L) ∧ total F.q (push a L) ≤ F.q a + total F.q L := by
  induction L generalizing a with
  | nil => exact ⟨by simpa [ok, push], le_rfl⟩
  | cons b L ih =>
    rw [ok, List.forall_mem_cons] at h
    obtain ⟨up, down, eq⟩ := F.compare ha h.1
    obtain ⟨p, e⟩ := ih down h.2
    rw [push, ok, List.forall_mem_cons, total, total]
    exact ⟨⟨up, p⟩, by linarith⟩

theorem network_cost {L : List (Profile Ω)} (h : F.ok L) :
    F.ok (network L) ∧ total F.q (network L) ≤ total F.q L := by
  induction L with
  | nil => exact ⟨h, le_rfl⟩
  | cons a L ih =>
    rw [ok, List.forall_mem_cons] at h
    obtain ⟨p, v⟩ := ih h.2
    obtain ⟨e, d⟩ := F.push_cost h.1 p
    rw [network, total]
    exact ⟨e, by linarith⟩

theorem column_cost {a : Profile Ω} (h : F.good a) (n : ℕ) :
    F.ok (column a n) ∧ total F.q (column a n) = harmonic n * F.q a := by
  induction n with
  | zero => simp [ok, column, total, harmonic]
  | succ n ih =>
    have k := F.dilate h ((n:ℝ)+1)⁻¹ (by positivity)
    rw [column, ok, List.forall_mem_cons, total, ih.2, k.2]
    refine ⟨⟨k.1, ih.1⟩, ?_⟩
    unfold harmonic
    rw [Finset.sum_range_succ]; ring

theorem pair_cost {a b : Profile Ω} (ha : F.good a) (hb : F.good b) (n : ℕ) :
    F.ok (pairNet a b n) ∧ (∑ k ∈ Finset.range (n+n), F.q (atRank (pairNet a b n) k)) ≤
      harmonic n * (F.q a + F.q b) := by
  have ca := F.column_cost ha n
  have cb := F.column_cost hb n
  have e : F.ok (column a n ++ column b n) := by
    intro x hx
    exact (List.mem_append.mp hx).elim (ca.1 x) (cb.1 x)
  have h : F.ok (pairNet a b n) ∧ total F.q (pairNet a b n) ≤
      total F.q (column a n ++ column b n) := F.network_cost e
  rw [total_append, ca.2, cb.2, ← mul_add, total_eq, length_pairNet] at h
  exact h

end Cost


theorem harmonic_double (n : ℕ) (p : 0 < n) :
    harmonic n + 1/2 ≤ harmonic (n+n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast p
  have e : (1:ℝ)/2 = ∑ _k ∈ Finset.range n, (2*(n:ℝ))⁻¹ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  unfold harmonic
  rw [Finset.sum_range_add, e]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
  have h : (k:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hk
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

theorem harmonic_large (N : ℕ) (x : ℝ) : ∃ n, N ≤ n ∧ 0 < n ∧ x < harmonic n := by
  have grow (m : ℕ) : ∃ n, N ≤ n ∧ 0 < n ∧ (m:ℝ) / 2 ≤ harmonic n := by
    induction m with
    | zero =>
      refine ⟨N+1, by omega, by omega, ?_⟩
      rw [Nat.cast_zero, zero_div]
      exact Finset.sum_nonneg fun i _ => by positivity
    | succ m ih =>
      obtain ⟨n, l, p, h⟩ := ih
      refine ⟨n+n, by omega, by omega, ?_⟩
      push_cast
      linarith [harmonic_double n p]
  obtain ⟨m, hm⟩ := exists_nat_gt (2*x)
  obtain ⟨n, l, p, h⟩ := grow m
  exact ⟨n, l, p, by linarith⟩

/-- A lower bound for the first and last blocks, with no sign restriction on D. -/
theorem three_blocks {C D : ℝ} {K n : ℕ} (hc : 0 ≤ C) (hn : 0 < n) (hK : K ≤ n)
    (v : ℕ → ℝ)
    (low : ∀ i, i < n+n → -C ≤ ((i:ℝ)+1)*v i)
    (mid : ∀ i, K ≤ i → i < n → D ≤ ((i:ℝ)+1)*v i) :
    D * harmonic n - (D + C) * harmonic K - C ≤ ∑ i ∈ Finset.range (n+n), v i := by
  have base (i : ℕ) (h : i < n+n) : -C / ((i:ℝ)+1) ≤ v i := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact low i h
  have lead : -C * harmonic K ≤ ∑ i ∈ Finset.range K, v i := by
    unfold harmonic
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← div_eq_mul_inv]
    exact base i (by have := Finset.mem_range.mp hi; omega)
  have bottom : -C ≤ ∑ i ∈ Finset.range n, v (n+i) := by
    have np : (0:ℝ) < n := by exact_mod_cast hn
    calc
      -C = ∑ _ ∈ Finset.range n, -C/(n:ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact (mul_div_cancel₀ _ np.ne').symm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := Finset.mem_range.mp hi
        refine le_trans ?_ (base (n+i) (by omega))
        rw [div_le_div_iff₀ np (by positivity)]
        exact mul_le_mul_of_nonpos_left (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) i)])
          (neg_nonpos.mpr hc)
  have core : D*(harmonic n - harmonic K) ≤ ∑ i ∈ Finset.range (n-K), v (K+i) := by
    have he : harmonic n - harmonic K =
        ∑ i ∈ Finset.range (n-K), (((K+i : ℕ):ℝ)+1)⁻¹ := by
      unfold harmonic
      have e := Finset.sum_range_add (fun i : ℕ => ((i:ℝ)+1)⁻¹) K (n-K)
      rw [Nat.add_sub_of_le hK] at e
      rw [e, add_sub_cancel_left]
    rw [he, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    exact mid _ (by omega) (by have := Finset.mem_range.mp hi; omega)
  have split := Finset.sum_range_add v K (n-K)
  rw [Nat.add_sub_of_le hK] at split
  rw [Finset.sum_range_add, split]
  linarith

namespace Cost
variable (F : Cost Ω)

/-- For every threshold strictly above the target, there are good profiles
    sandwiched arbitrarily close to the sum, with cost at most the threshold. -/
theorem approximate {a b : Profile Ω} (ha : F.good a) (hb : F.good b)
    {D : ℝ} (hd : F.q a + F.q b < D) (K : ℕ) :
    ∃ k, K ≤ k ∧ ∃ u, F.good u ∧ F.q u ≤ D ∧ u ≤ a + b ∧
      scale ((k:ℝ)+1) (a+b) ≤ scale ((k:ℝ)+2) u := by
  obtain ⟨C, hc, bd⟩ := F.bounded ha hb
  have pd := sub_pos.mpr hd
  obtain ⟨n, kN, hn, large⟩ := harmonic_large K (((D + C)*harmonic K + C) / (D - (F.q a + F.q b)))
  rw [div_lt_iff₀ pd] at large
  obtain ⟨okN, cap⟩ := F.pair_cost ha hb n
  let W := atRank (pairNet a b n)
  let U (k : ℕ) := scale ((k:ℝ)+1) (W k)
  have hU (k : ℕ) (hk : k < n+n) :
      F.good (U k) ∧ F.q (U k) = ((k:ℝ)+1)*F.q (W k) :=
    F.dilate (okN _ (atRank_mem (by simpa using hk))) _ (by positivity)
  have upper (k : ℕ) (hk : k < n+n) : U k ≤ a+b :=
    bound_above (F.nonneg ha) (F.nonneg hb) hk
  have lower (k : ℕ) (hk : k < n) : scale ((k:ℝ)+1) (a+b) ≤ scale ((k:ℝ)+2) (U k) := by
    intro x
    have e : (a+b) x ≤ ((k:ℝ)+2) * W k x := bound_below (F.nonneg ha) (F.nonneg hb) hk x
    change ((k:ℝ)+1)*(a+b) x ≤ ((k:ℝ)+2)*(((k:ℝ)+1)*W k x)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  by_contra nope
  have low (k) (hk : k < n+n) : -C ≤ ((k:ℝ)+1)*F.q (W k) := by
    rw [← (hU k hk).2]
    exact bd _ (hU k hk).1 (upper k hk)
  have mid (k) (l : K ≤ k) (hk : k < n) : D ≤ ((k:ℝ)+1)*F.q (W k) := by
    have h : k < n+n := by omega
    rw [← (hU k h).2]
    refine le_of_not_gt fun t => nope ⟨k, l, U k, (hU k h).1, t.le, upper k h, lower k hk⟩
  have z := (three_blocks hc hn kN (fun k => F.q (W k)) low mid).trans cap
  linarith

/-- The sublevel closure assumption is required only at a+b, and only for
    uniform relative approximations from below. -/
theorem subadditive {a b : Profile Ω} (ha : F.good a) (hb : F.good b)
    (closed : ∀ D : ℝ, (∀ K : ℕ, ∃ k, K ≤ k ∧ ∃ u, F.good u ∧ F.q u ≤ D ∧ u ≤ a+b ∧
      scale ((k:ℝ)+1) (a+b) ≤ scale ((k:ℝ)+2) u) → F.good (a+b) ∧ F.q (a+b) ≤ D) :
    F.good (a+b) ∧ F.q (a+b) ≤ F.q a + F.q b := by
  have h (D : ℝ) (hd : F.q a + F.q b < D) := closed D (F.approximate ha hb hd)
  refine ⟨(h _ (lt_add_one _)).1, le_of_not_gt fun p => ?_⟩
  obtain ⟨D, hD, pD⟩ := exists_between p
  exact pD.not_ge (h D hD).2

end Cost

end HarmonicSort
