import ConvexSwap

/-!
Only two separate local product decompositions. All approximation budgets
are chosen before the Laurent parameter. The last row uses the initial
approximation and no local product decomposition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise Topology
noncomputable section
namespace TwinZeros
variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]
def shortPol (z B U V : D) (e : ℝ) : D :=
  (e⁻¹)^2 • z + B + e • U + e^3 • V

structure ShortFrame (G : Geometry D A) (z B U V : D) : Prop where
  cz : G.cvx z
  cb : G.cvx B
  cu : G.cvx U
  cv : G.cvx V

theorem shortGaps {G : Geometry D A} {z B U V : D} (a : ShortFrame G z B U V)
    {e : ℝ} (he : 0 < e) :
    let H := shortPol z B U V e
    G.cvx H ∧ G.cvx (H - (e⁻¹)^2 • z) ∧ G.cvx (H-B) ∧
      G.cvx (H-e • U) ∧ G.cvx (H-e^3 • V) := by
  have z' := G.scale (show 0 ≤ (e⁻¹)^2 by positivity) a.cz
  have u' := G.scale he.le a.cu
  have v' := G.scale (show 0 ≤ e^3 by positivity) a.cv
  have zb := G.add z' a.cb
  dsimp only [shortPol]
  refine ⟨G.add (G.add zb u') v', ?_, ?_, ?_, ?_⟩
  · convert G.add (G.add a.cb u') v' using 1
    abel
  · convert G.add (G.add z' u') v' using 1
    abel
  · convert G.add zb v' using 1
    abel
  · convert G.add zb u' using 1
    abel

structure ShortRows (G : Geometry D A) (E : Errors A) (sized : (ℕ → D) → Prop)
    (n : ℕ) (X : A) where
  data : ConvexSignData G
  k : ℕ
  d : ℕ
  z : D
  B : ℕ → D
  U : ℕ → D
  V : ℕ → D
  frame (i : ℕ) : ShortFrame G z (B i) (U i) (V i)
  fibre : G.cl z * X = 0
  first : Within E k (fun i => G.gen (B i) ^ (n+1)) (fun _ => X)
  row0 : Within E k (fun i => G.ordinary n z (B i) (U i)) (fun i => G.cl (B i) * X)
  row1 : Within E k (fun i => G.ordinary n z (B i) (V i)) (fun i => G.cl (U i) * X)
  stable : ∀ y : ℕ → A, E.small y → E.small (fun i => G.cl (V i) * y i)
  size (a : ℕ) : sized (fun i => shortPol z (B i) (U i) (V i) (eps d a i))
  degrees (i : ℕ) {e : ℝ} : 0 < e → e ≤ 1 →
    let H := shortPol z (B i) (U i) (V i) e
    e^2 * G.deg H (U i) ≤ budget d i ∧ e^2 * G.deg H (V i) ≤ budget d i

variable {G : Geometry D A} {E : Errors A} {sized : (ℕ → D) → Prop}
  {n : ℕ} {Q : A → ℝ} {X : A}

namespace ShortRows
variable (p : ShortRows G E sized n X)

def H (a i : ℕ) := shortPol p.z (p.B i) (p.U i) (p.V i) (eps p.d a i)

theorem outer (a : ℕ) :
    Within E (p.k+3) (fun i => G.gen (p.H a i) ^ (n+1)) (fun _ => X) :=
  p.first.mono (by omega) fun i =>
    Geometry.enlarge (shortGaps (p.frame i) (eps_pos p.d a i)).2.2.1 _


theorem inner (a : ℕ) :
    Within E (p.k+3) (fun i => G.term (n+1) (p.H a i) (budget a i)⁻¹)
      (fun i => G.cl (p.H a i) * X) := by
  let e := eps p.d a
  let T (i : ℕ) := G.term (n+1) (p.H a i) (budget a i)⁻¹
  have pos (i : ℕ) : 0 < e i := eps_pos ..
  have le (i : ℕ) : e i ≤ 1 := eps_le ..
  have frame (i : ℕ) := shortGaps (p.frame i) (pos i)
  have deg (i : ℕ) := p.degrees i (pos i) (le i)
  have r0 : Within E (p.k+1) T (fun i => G.cl (p.B i)*X) := by
    apply Within.difference
    apply p.row0.mono le_rfl
    intro i v hv
    unfold T
    rw [←eps_mul p.d a i]
    have h := frame i
    have ep := pos i
    simpa only [Algebra.smul_def,map_one,one_mul,H,e] using swap_transfer (a := e i) (t := e i)
      (b := 1) p.data ep ep.le (le i) ep.le (by ring) (by field_simp)
      (p.frame i).cz h.1 h.2.1 h.2.2.1 h.2.2.2.1 (deg i).1 hv
  have r1 : Within E (p.k+1) T (fun i => e i • (G.cl (p.U i)*X)) := by
    apply Within.difference
    apply p.row1.scale e (fun i => ⟨(pos i).le,le i⟩)
    intro i v hv
    unfold T
    rw [←eps_mul p.d a i]
    have h := frame i
    have ep := pos i
    exact swap_transfer (a := 1) (t := e i ^ 3) (b := e i)
      p.data ep zero_le_one le_rfl (by positivity) (by ring) (by field_simp)
      (p.frame i).cz h.1 h.2.1 h.2.2.1 h.2.2.2.2 (deg i).2 hv
  have r2 : Within E p.k T (fun i => e i ^ 3 • (G.cl (p.V i)*X)) := by
    apply (p.first.left (fun i => G.cl (p.V i)) p.stable).scale _
      (fun i => ⟨pow_nonneg (pos i).le _,pow_le_one₀ (pos i).le (le i)⟩)
    rintro i _ ⟨v,hv,rfl⟩
    have h := frame i
    have ep := pos i
    unfold T
    rw [←eps_mul p.d a i]
    have cv := G.scale (show 0 ≤ e i ^ 3 by positivity) (p.frame i).cv
    refine ⟨1,e i ^3 • p.V i,v, Geometry.enlarge h.2.2.1 _ hv,by simp,
      p.data.accepted cv,Geometry.dom_extend (Geometry.dom_self cv) h.2.2.2.2, ?_,?_⟩
    · rw [map_smul,smul_eq_mul]
      convert mul_le_mul_of_nonneg_right (deg i).2 ep.le using 1
      dsimp only [H,e]
      ring
    · simp only [map_smul,mul_assoc,Algebra.smul_def,map_one,one_mul]
  have all := (r0.add r1).add (r2.mono (l := p.k+2) (by omega) (fun _ => Set.Subset.rfl))
  convert all using 1
  funext i
  simp only [H,shortPol,map_add,map_smul,add_mul,mul_assoc,p.fibre,e,
    Algebra.smul_def,mul_zero,zero_add]

include p in
theorem nonnegative (h : SignEstimate G E sized (n+1) Q) : 0 ≤ Q X := by
  obtain ⟨c, hc⟩ := h X (p.k+3)
  have est := hc (p.H (c+1)) (c+1) (p.size _) (fun i => (shortGaps (p.frame i)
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

end ShortRows
#print axioms ShortRows.nonnegative
end TwinZeros
