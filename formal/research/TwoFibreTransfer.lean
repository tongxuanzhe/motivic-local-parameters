import TwoFibreScale

/-!
The two indicated nef classes are used simultaneously. No assumption
that their product vanishes, nor any identification of the two maps.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise Topology
noncomputable section
namespace TwinZeros
variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]

def duo (z w B U V : D) (e : ℝ) : D :=
  (e⁻¹)^4 • z + (e⁻¹)^4 • w + B + e^3 • U + e^9 • V

structure TwoFrame (G : Geometry D A) (z w B U V : D) : Prop where
  cz : G.cvx z
  cw : G.cvx w
  cb : G.cvx B
  cu : G.cvx U
  cv : G.cvx V
  ev : G.eff V

theorem duoGaps {G : Geometry D A} {z w B U V : D} (p : TwoFrame G z w B U V)
    {e : ℝ} (he : 0 < e) :
    let H := duo z w B U V e
    G.cvx H ∧ G.cvx (H-B) ∧ G.cvx (H-e^3 • U) ∧ G.cvx (H-e^9 • V) ∧
      ∀ s, s = z ∨ s = w → G.cvx s ∧ G.cvx (H - (e⁻¹)^4 • s) := by
  have z' := G.scale (show 0 ≤ (e⁻¹)^4 by positivity) p.cz
  have w' := G.scale (show 0 ≤ (e⁻¹)^4 by positivity) p.cw
  have u' := G.scale (show 0 ≤ e^3 by positivity) p.cu
  have v' := G.scale (show 0 ≤ e^9 by positivity) p.cv
  have zw := G.add z' w'
  have uv := G.add u' v'
  dsimp only [duo]
  refine ⟨G.add (G.add (G.add zw p.cb) u') v', ?_, ?_, ?_, ?_⟩
  · convert G.add zw uv using 1
    abel
  · convert G.add (G.add zw p.cb) v' using 1
    abel
  · convert G.add (G.add zw p.cb) u' using 1
    abel
  · rintro s (rfl|rfl)
    · refine ⟨p.cz,?_⟩
      convert G.add (G.add w' p.cb) uv using 1
      abel
    · refine ⟨p.cw,?_⟩
      convert G.add (G.add z' p.cb) uv using 1
      abel

namespace Geometry
variable (G : Geometry D A)

def doubleRow (n : ℕ) (z w B U : D) (S : Set D) : Set A :=
  {x | ∃ s, (s=z ∨ s=w) ∧ ∃ v ∈ S, G.eff v ∧ G.dom U v ∧
    ∃ y ∈ G.gen B ^ n, G.cl s * (G.cl v * y) = x}

variable {G} {z w H B U V : D} {S : Set D} {a b t e d : ℝ} {n : ℕ}

theorem doubleTransfer {x : A} (he : 0 < e) (le : e ≤ 1)
    (ht : 0 ≤ t) (ha : |a| ≤ (e⁻¹)^2)
    (eq1 : a^2 * t = e^5) (eq2 : a * (t * (e⁻¹)^4) = b)
    (fib : ∀ s, s=z ∨ s=w → G.cvx s ∧ G.cvx (H - (e⁻¹)^4 • s))
    (hb : G.cvx (H-B)) (hu : G.cvx (H-t • U))
    (deg : ∀ v ∈ S, e^4 * G.deg H v ≤ d)
    (hx : x ∈ G.doubleRow n z w B U S) :
    b • x ∈ G.flex (n+1) H ((e⁻¹)^2) (d*e) := by
  obtain ⟨s,hs,v,hv,hf,hd,y,hy,rfl⟩ := hx
  obtain ⟨cf,gap⟩ := fib _ hs
  refine ⟨a, t • v, G.cl ((e⁻¹)^4 • s) * y, ?_, ?_, G.scale_eff ht hf,
    dom_extend (dom_scale hd ht) hu, ?_, ?_⟩
  · rw [pow_succ']
    exact Set.mul_mem_mul ⟨_, dom_extend (dom_self (G.scale (by positivity) cf)) gap, rfl⟩
      (enlarge hb n hy)
  · exact ha.trans (le_self_pow₀ (one_le_pow₀ (one_le_inv₀ he |>.mpr le)) (by omega))
  · rw [map_smul, smul_eq_mul, ← mul_assoc, eq1]
    convert mul_le_mul_of_nonneg_right (deg _ hv) he.le using 1
    ring
  · rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, mul_assoc a, eq2]
    congr 1
    ring

theorem doubleLast {x : A} (he : 0 < e) (le : e ≤ 1) (hv : G.cvx V) (ev : G.eff V)
    (hb : G.cvx (H-B)) (gap : G.cvx (H-e^9 • V))
    (deg : e^8 * G.deg H V ≤ d) (hx : x ∈ G.gen B ^ (n+1)) :
    (e^9) • (G.cl V * x) ∈ G.flex (n+1) H ((e⁻¹)^2) (d*e) := by
  refine ⟨1,e^9 • V,x,enlarge hb _ hx,?_, G.scale_eff (by positivity) ev,
    dom_extend (dom_self (G.scale (by positivity) hv)) gap,?_,?_⟩
  · rw [abs_one]
    exact one_le_pow₀ (one_le_pow₀ ((one_le_inv₀ he).mpr le))
  · rw [map_smul, smul_eq_mul]
    convert mul_le_mul_of_nonneg_right deg he.le using 1
    ring
  · simp only [map_smul, one_smul, smul_mul_assoc]

end Geometry
#print axioms duoGaps
#print axioms Geometry.doubleTransfer
#print axioms Geometry.doubleLast
end TwinZeros
