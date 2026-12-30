import TwinApproximation

/-!
The single-class sign implication. The uniform sign estimate and the
local decompositions are explicit inputs. No geometric existence assertion
is made in this file. The exponent in the final choice of polarization is
chosen after obtaining the uniform loss in the sign inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise Topology
noncomputable section
namespace TwinZeros

variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]

/-- A restriction of the quantitative sign input to inverse-power tolerances. -/
def SignEstimate (G : Geometry D A) (E : Errors A) (sized : (ℕ → D) → Prop)
    (n : ℕ) (Q : A → ℝ) : Prop :=
  ∀ (X : A) (k : ℕ), ∃ c : ℕ, ∀ (H : ℕ → D) (a : ℕ),
    sized H → (∀ i, G.cvx (H i)) →
    Within E k (fun i => G.gen (H i) ^ n) (fun _ => X) →
    Within E k (fun i => G.term n (H i) (budget a i)⁻¹) (fun i => G.cl (H i) * X) →
    ∀ᶠ i in atTop, -(budget c i * (budget a i)⁻¹) ≤ Q X

def eps (d a i : ℕ) := (budget (d+a) i)⁻¹

theorem eps_pos (d a i : ℕ) : 0 < eps d a i :=
  inv_pos.mpr (budget_pos _ _)

theorem eps_le (d a i : ℕ) : eps d a i ≤ 1 :=
  inv_le_one_of_one_le₀ (budget_ge _ _)

theorem eps_mul (d a i : ℕ) : budget d i * eps d a i = (budget a i)⁻¹ := by
  have h := (budget_pos d i).ne'
  unfold eps
  rw [show budget (d+a) i = budget d i * budget a i from pow_add _ _ _]
  field_simp

/-- The four rows of local decompositions have a common, fixed bound.
Here the middle degree is n+1. -/
structure LocalRows (G : Geometry D A) (E : Errors A) (sized : (ℕ → D) → Prop)
    (n : ℕ) (X : A) where
  k : ℕ
  d : ℕ
  z : D
  B : ℕ → D
  U : ℕ → D
  V : ℕ → D
  W : ℕ → D
  frame (i : ℕ) : ConvexFrame G z (B i) (U i) (V i) (W i)
  fibre : G.cl z * X = 0
  first : Within E k (fun i => G.gen (B i) ^ (n+1)) (fun _ => X)
  row0 : Within E k (fun i => G.ordinary n z (B i) (U i)) (fun i => G.cl (B i) * X)
  row1 : Within E k (fun i => G.ordinary n z (B i) (V i)) (fun i => G.cl (U i) * X)
  row2 : Within E k (fun i => G.ordinary n z (B i) (W i)) (fun i => G.cl (V i) * X)
  stable : ∀ y : ℕ → A, E.small y → E.small (fun i => G.cl (W i) * y i)
  size (a : ℕ) : sized (fun i => polarize z (B i) (U i) (V i) (W i) (eps d a i))
  degrees (i : ℕ) {e : ℝ} : 0 < e → e ≤ 1 →
    let H := polarize z (B i) (U i) (V i) (W i) e
    G.deg H z ≤ budget d i ∧ e^5 * G.deg H (W i) ≤ budget d i

variable {G : Geometry D A} {E : Errors A} {sized : (ℕ → D) → Prop}
  {n : ℕ} {Q : A → ℝ} {X : A}

namespace LocalRows
variable (p : LocalRows G E sized n X)

def H (a i : ℕ) := polarize p.z (p.B i) (p.U i) (p.V i) (p.W i) (eps p.d a i)

theorem outer (a : ℕ) :
    Within E (p.k+2) (fun i => G.gen (p.H a i) ^ (n+1)) (fun _ => X) :=
  p.first.mono (by omega) fun i =>
    Geometry.enlarge (gaps (p.frame i) (eps_pos p.d a i)).2.2.1 _

theorem inner (a : ℕ) :
    Within E (p.k+2) (fun i => G.term (n+1) (p.H a i) (budget a i)⁻¹)
      (fun i => G.cl (p.H a i) * X) := by
  let e := eps p.d a
  let T (i : ℕ) := G.term (n+1) (p.H a i) (budget a i)⁻¹
  have bounds (i j : ℕ) : 0 ≤ e i ^ j ∧ e i ^ j ≤ 1 :=
    ⟨pow_nonneg (eps_pos p.d a i).le _, pow_le_one₀ (eps_pos p.d a i).le (eps_le ..)⟩
  have tr (j : ℕ) (L : ℕ → D)
      (h : ∀ i, G.cvx (p.H a i - (e i ^ j * e i ^ 2) • L i))
      (Y : ℕ → A)
      (w : Within E p.k (fun i => G.ordinary n p.z (p.B i) (L i)) Y) :
      Within E p.k T (fun i => e i ^ j • Y i) := by
    apply w.scale _ (fun i => bounds i j)
    intro i v hv
    obtain ⟨_, hz, hb, _⟩ := gaps (p.frame i) (eps_pos p.d a i)
    unfold T
    rw [← eps_mul p.d a i]
    exact Geometry.transfer (eps_pos p.d a i) (eps_le ..) (bounds i j).1
      (p.frame i).cz (p.frame i).ez hz hb (h i)
      (p.degrees i (eps_pos p.d a i) (eps_le ..)).1 hv
  have r0 := tr 0 p.U (fun i => by
    simpa only [pow_zero, one_mul, H, e] using (gaps (p.frame i) (eps_pos p.d a i)).2.2.2.1) _ p.row0
  have r1 := tr 2 p.V (fun i => by
    rw [← pow_add]
    exact (gaps (p.frame i) (eps_pos p.d a i)).2.2.2.2.1) _ p.row1
  have r2 := tr 4 p.W (fun i => by
    rw [← pow_add]
    exact (gaps (p.frame i) (eps_pos p.d a i)).2.2.2.2.2) _ p.row2
  have r3 : Within E p.k T (fun i => e i ^ 6 • (G.cl (p.W i) * X)) := by
    apply (p.first.left (fun i => G.cl (p.W i)) p.stable).scale _ (fun i => bounds i 6)
    rintro i _ ⟨v, hv, rfl⟩
    have h := gaps (p.frame i) (eps_pos p.d a i)
    unfold T
    rw [← eps_mul p.d a i]
    exact Geometry.last_term (eps_pos p.d a i) (p.frame i).cw (p.frame i).ew h.2.2.1
      h.2.2.2.2.2 (p.degrees i (eps_pos p.d a i) (eps_le ..)).2 hv
  have total := (r0.add r1).add (r2.add r3)
  convert total using 1
  funext i
  simp only [H, polarize, map_add, map_smul, add_mul, smul_mul_assoc,
    p.fibre, pow_zero, add_assoc, e]
  simp only [Algebra.smul_def, mul_zero, zero_add, map_one, one_mul]

include p in
theorem nonnegative (h : SignEstimate G E sized (n+1) Q) : 0 ≤ Q X := by
  obtain ⟨c, hc⟩ := h X (p.k+2)
  have est := hc (p.H (c+1)) (c+1) (p.size _) (fun i => (gaps (p.frame i)
    (eps_pos p.d (c+1) i)).1) (p.outer _) (p.inner _)
  have bound : ∀ᶠ i : ℕ in atTop, -(((i:ℝ)+2)⁻¹) ≤ Q X := by
    filter_upwards [est] with i hi
    have hE := eps_mul c 1 i
    change -(budget c i * eps c 1 i) ≤ Q X at hi
    rw [hE] at hi
    simpa [budget] using hi
  have lim : Tendsto (fun i : ℕ => -(((i:ℝ)+2)⁻¹)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using hlim.inv_tendsto_atTop.neg
  exact le_of_tendsto lim bound

end LocalRows
#print axioms LocalRows.nonnegative
end TwinZeros
