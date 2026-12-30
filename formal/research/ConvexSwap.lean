import TwinSign

/-!
One convex summand is distinguished in the completed inequality.
The axiom 'accepted' is used only for a convex divisor. It does not
assert that a pointwise representative of the limit is nonnegative.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Filter
open scoped Pointwise
noncomputable section
namespace TwinZeros
variable {D A : Type*} [AddCommGroup D] [Module ℝ D] [CommRing A] [Algebra ℝ A]
  [Algebra ℂ A]

def differences (S : Set A) := {a | ∃ b ∈ S, ∃ c ∈ S, b-c=a}

theorem Express.difference {b : ℝ} {S : Set A} {x : A}
    (h : Express b (differences S) x) (hb : 0 ≤ b) :
    Express (b+b) S x := by
  obtain ⟨l,hl,he,rfl⟩ := h
  have aux (m : List (ℂ × A))
      (ok : ∀ p ∈ m, ‖p.1‖ ≤ b ∧ p.2 ∈ differences S) :
      ∃ w : List (ℂ × A), w.length = m.length+m.length ∧
        (∀ p ∈ w, ‖p.1‖ ≤ b ∧ p.2 ∈ S) ∧ evalList w = evalList m := by
    induction m with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons p m ih =>
      obtain ⟨hp,u,hu,v,hv,e⟩ := ok p (by simp)
      obtain ⟨w,lw,ow,ew⟩ := ih fun q hq => ok q (List.mem_cons_of_mem p hq)
      refine ⟨(p.1,u)::(-p.1,v)::w, ?_, ?_, ?_⟩
      · simp only [List.length_cons, lw]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp,hu⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨by simpa using hp,hv⟩
        exact ow _ hq
      · change p.1 • u + (-p.1 • v + evalList w) = p.1 • p.2 + evalList m
        rw [ew, ← e, smul_sub, neg_smul]
        abel
  obtain ⟨w,lw,ow,ew⟩ := aux l he
  refine ⟨w, ?_,fun q hq => ⟨(ow q hq).1.trans (le_add_of_nonneg_right hb),
    (ow q hq).2⟩,ew⟩
  rw [lw,Nat.cast_add]
  exact add_le_add hl hl

theorem Within.difference {k : ℕ} {E : Errors A} {x : ℕ → A} {S : ℕ → Set A}
    (h : Within E k (fun i => differences (S i)) x) :
    Within E (k+1) S x := by
  obtain ⟨y,b,sm⟩ := h
  exact ⟨y,fun i => ((b i).difference (budget_pos _ _).le).mono
    (twice_le k i) Set.Subset.rfl,sm⟩

structure ConvexSignData (G : Geometry D A) : Prop where
  accepted : ∀ {x}, G.cvx x → G.eff x
  degree : ∀ {h x}, G.cvx h → G.cvx x → 0 ≤ G.deg h x

variable {G : Geometry D A} {H B U V z : D} {e b t a d : ℝ} {n : ℕ}

theorem split_convex {u : D} (h : G.dom V u) :
    ∃ v w, G.cvx v ∧ G.cvx w ∧ v+w=V ∧ v-w=u := by
  refine ⟨(2⁻¹:ℝ) • (V+u), (2⁻¹:ℝ) • (V-u),
    G.scale (by norm_num) h.1, G.scale (by norm_num) h.2, ?_, ?_⟩ <;> module

theorem swap_transfer (data : ConvexSignData G) (he : 0 < e)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t)
    (small : a^2*t = e^3) (value : a*t*(e⁻¹)^2=b)
    (hz : G.cvx z) (ch : G.cvx H)
    (cz : G.cvx (H - (e⁻¹)^2 • z)) (cb : G.cvx (H-B))
    (cv : G.cvx (H-t • V)) (dv : e^2 * G.deg H V ≤ d)
    {x : A} (hx : x ∈ G.ordinary n z B V) :
    b • x ∈ differences (G.term (n+1) H (d*e)) := by
  obtain ⟨_,⟨u,hu,rfl⟩,y,hy,rfl⟩ := hx
  obtain ⟨v,w,p,q,vw,sub⟩ := split_convex hu
  have pieces (i j : D) (ci : G.cvx i) (cj : G.cvx j) (sum : i+j=V) :
      b • (G.cl z * (G.cl i * y)) ∈ G.term (n+1) H (d*e) := by
    have subcv : G.cvx (H-t • i) := by
      rw [← sum, smul_add] at cv
      convert G.add cv (G.scale ht cj) using 1
      abel
    refine ⟨a, t • i, G.cl ((e⁻¹)^2 • z)*y, ?_, by rwa [abs_of_nonneg ha],
      data.accepted (G.scale ht ci), Geometry.dom_extend
        (Geometry.dom_self (G.scale ht ci)) subcv, ?_, ?_⟩
    · rw [pow_succ']
      exact Set.mul_mem_mul
        ⟨_, Geometry.dom_extend (Geometry.dom_self (G.scale (by positivity) hz)) cz,rfl⟩
        (Geometry.enlarge cb n hy)
    · have mono : G.deg H i ≤ G.deg H V := by
        rw [←sum,map_add]
        exact le_add_of_nonneg_right (data.degree ch cj)
      rw [map_smul,smul_eq_mul,←mul_assoc,small]
      calc
        _ ≤ e^3*G.deg H V := by gcongr
        _ = (e^2*G.deg H V)*e := by ring
        _ ≤ d*e := mul_le_mul_of_nonneg_right dv he.le
    · rw [map_smul,map_smul,←value]
      simp only [Algebra.smul_def,map_mul,map_pow]
      ring
  refine ⟨_,pieces v w p q vw,_,pieces w v q p ((add_comm ..).trans vw),?_⟩
  rw [← sub,map_sub,sub_mul,mul_sub]
  simp only [Algebra.smul_def,mul_sub]

#print axioms Express.difference
#print axioms swap_transfer
end TwinZeros
