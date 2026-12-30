import TwoFibreTransfer
/-!
Only eventual degree bounds are required. All local approximations are
chosen before the scale, which is chosen after the polynomial loss in
the sign estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise Topology
noncomputable section
namespace TwinZeros

variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A] {E : Errors A}

def Errors.tails (E : Errors A) : Prop :=
  ∀ {f g : ℕ → A}, E.small f → f =ᶠ[atTop] g → E.small g

theorem Within.late {S T : ℕ → Set A} {x : ℕ → A} {k : ℕ}
    (h : Within E k S x) (ht : E.tails) (hs : ∀ᶠ i in atTop, S i ⊆ T i) :
    Within E k T x := by
  classical
  obtain ⟨y,p,q⟩ := h
  refine ⟨fun i => if S i ⊆ T i then y i else 0, ?_, ht q ?_⟩
  · intro i
    dsimp only
    split
    · exact (p i).mono le_rfl (by assumption)
    · exact ⟨[], by simpa using (budget_pos k i).le, by simp, by simp [evalList]⟩
  · filter_upwards [hs] with i hi
    simp only [hi, ite_true]

theorem Within.lateScale {S T : ℕ → Set A} {x : ℕ → A} {k : ℕ}
    (h : Within E k S x) (ht : E.tails) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hf : ∀ᶠ i in atTop, ∀ a ∈ S i, b i • a ∈ T i) :
    Within E k T (fun i => b i • x i) := by
  apply Within.late (h.scale (T := fun i => (b i • ·) '' S i) b hb
    (fun _ a ha => ⟨a,ha,rfl⟩)) ht
  filter_upwards [hf] with i hi
  rintro _ ⟨x,hx,rfl⟩
  exact hi x hx

structure TwoFibreRows (G : Geometry D A) (E : Errors A) (sized : (ℕ → D) → Prop)
    (n : ℕ) (X : A) where
  law : G.massLaw n
  tails : E.tails
  k : ℕ
  d : ℕ
  z : D
  w : D
  B : ℕ → D
  U : ℕ → D
  V : ℕ → D
  S : ℕ → Set D
  frame (i : ℕ) : TwoFrame G z w (B i) (U i) (V i)
  fibreZ : G.cl z * X = 0
  fibreW : G.cl w * X = 0
  first : Within E k (fun i => G.gen (B i) ^ (n+1)) (fun _ => X)
  row0 : Within E k (fun i => G.doubleRow n z w (B i) (U i) (S i))
    (fun i => G.cl (B i) * X)
  row1 : Within E k (fun i => G.doubleRow n z w (B i) (V i) (S i))
    (fun i => G.cl (U i) * X)
  stable : ∀ y : ℕ → A, E.small y → E.small (fun i => G.cl (V i) * y i)
  powStable : ∀ a : ℕ, ∀ y, E.small y → E.small (fun i => ((eps d a i)⁻¹)^2 • y i)
  size (a : ℕ) : sized (fun i => ((eps d a i)⁻¹)^2 • duo z w (B i) (U i) (V i) (eps d a i))
  degrees (a : ℕ) : ∀ᶠ i in atTop,
    let e := eps d a i
    let H := duo z w (B i) (U i) (V i) e
    (∀ v ∈ S i, e^4 * G.deg H v ≤ budget d i) ∧ e^8 * G.deg H (V i) ≤ budget d i

variable {G : Geometry D A} {sized : (ℕ → D) → Prop}
  {n : ℕ} {Q : A → ℝ} {X : A}

namespace TwoFibreRows
variable (p : TwoFibreRows G E sized n X)

def H (a i : ℕ) := duo p.z p.w (p.B i) (p.U i) (p.V i) (eps p.d a i)
def bigH (a i : ℕ) := ((eps p.d a i)⁻¹)^2 • p.H a i

theorem outer (a : ℕ) :
    Within E (p.k+2) (fun i => G.gen (p.bigH a i) ^ (n+1)) (fun _ => X) := by
  apply p.first.mono (by omega)
  intro i
  have h := duoGaps (p.frame i) (eps_pos p.d a i)
  have l : 1 ≤ ((eps p.d a i)⁻¹)^2 :=
    one_le_pow₀ ((one_le_inv₀ (eps_pos p.d a i)).mpr (eps_le ..))
  exact (Geometry.enlarge h.2.1 _).trans (Geometry.enlarge (Geometry.larger h.1 l) _)

theorem inner (a : ℕ) :
    Within E (p.k+2) (fun i => G.term (n+1) (p.bigH a i) (budget a i)⁻¹)
      (fun i => G.cl (p.bigH a i) * X) := by
  let e := eps p.d a
  let T (i : ℕ) := G.flex (n+1) (p.H a i) ((e i)⁻¹^2) (budget a i)⁻¹
  have pos (i : ℕ) : 0 < e i := eps_pos ..
  have le (i : ℕ) : e i ≤ 1 := eps_le ..
  have frame (i : ℕ) := duoGaps (p.frame i) (pos i)
  have bnd (i j : ℕ) : 0 ≤ e i ^ j ∧ e i ^ j ≤ 1 :=
    ⟨pow_nonneg (pos i).le _, pow_le_one₀ (pos i).le (le i)⟩
  have r0 : Within E p.k T (fun i => G.cl (p.B i)*X) := by
    apply p.row0.late p.tails
    filter_upwards [p.degrees a] with i deg
    intro v hv
    have h := frame i
    have ep := pos i
    have ha : |e i| ≤ (e i)⁻¹ ^ 2 :=
      (abs_of_pos ep).trans_le ((le i).trans (one_le_pow₀ ((one_le_inv₀ ep).mpr (le i))))
    unfold T
    rw [← eps_mul p.d a i]
    simpa only [Algebra.smul_def,map_one,one_mul,H,e] using Geometry.doubleTransfer (a := e i) (t := e i ^ 3)
      (b := 1) ep (le i) (bnd i 3).1 ha (by ring) (by field_simp)
      h.2.2.2.2 h.2.1 h.2.2.1 deg.1 hv
  have r1 : Within E p.k T (fun i => e i ^ 3 • (G.cl (p.U i)*X)) := by
    apply p.row1.lateScale p.tails _ (fun i => bnd i 3)
    filter_upwards [p.degrees a] with i deg
    intro v hv
    have h := frame i
    have ep := pos i
    unfold T
    rw [← eps_mul p.d a i]
    exact Geometry.doubleTransfer (a := (e i)⁻¹ ^ 2) (t := e i ^ 9) ep (le i)
      (bnd i 9).1 (le_of_eq (abs_of_nonneg (by positivity))) (by field_simp)
      (by field_simp) h.2.2.2.2 h.2.1 h.2.2.2.1 deg.1 hv
  have r2 : Within E p.k T (fun i => e i ^ 9 • (G.cl (p.V i)*X)) := by
    apply (p.first.left (fun i => G.cl (p.V i)) p.stable).lateScale p.tails _
      (fun i => bnd i 9)
    filter_upwards [p.degrees a] with i deg
    rintro _ ⟨v,hv,rfl⟩
    have h := frame i
    unfold T
    rw [← eps_mul p.d a i]
    exact Geometry.doubleLast (pos i) (le i) (p.frame i).cv (p.frame i).ev
      h.2.1 h.2.2.2.1 deg.2 hv
  have q : Within E (p.k+2) T (fun i => G.cl (p.H a i) * X) := by
    convert (r0.add r1).add (r2.mono (l := p.k+1) (by omega) (fun _ => Set.Subset.rfl)) using 1
    funext i
    simp only [H,duo,map_add,map_smul,add_mul,mul_assoc,p.fibreZ,p.fibreW,e,
      Algebra.smul_def,mul_zero,zero_add]
  exact q.normalize p.law (fun i => pow_pos (inv_pos.mpr (pos i)) 2) (p.powStable a)

include p in
theorem nonnegative (h : SignEstimate G E sized (n+1) Q) : 0 ≤ Q X := by
  obtain ⟨c, hc⟩ := h X (p.k+2)
  have est := hc (p.bigH (c+1)) (c+1) (p.size _) (fun i => G.scale (sq_nonneg _) (duoGaps (p.frame i) (eps_pos p.d (c+1) i)).1) (p.outer _) (p.inner _)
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

end TwoFibreRows
#print axioms Within.late
#print axioms Within.lateScale
#print axioms TwoFibreRows.outer
#print axioms TwoFibreRows.inner
#print axioms TwoFibreRows.nonnegative
end TwinZeros
