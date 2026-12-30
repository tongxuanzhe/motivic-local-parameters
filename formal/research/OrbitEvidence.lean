import OrbitDescent
import OrbitTags

/-! Two ways of reading a common spectrum, independently of automorphy. -/
noncomputable section
set_option autoImplicit false
open Matrix Polynomial
namespace OrbitFactor
variable {r : ℕ} {K : Type*} [Field K]

def SameOrbit (Y Z : Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ (n : ℕ) (G : Set (Matrix (Fin n) (Fin n) K))
    (O : Orbit G) (C : Matrix (Fin n) (Fin n) K),
    Central G C ∧ Nonempty (Reading O C Y) ∧ Nonempty (Reading O C Z)

/-- The i-th coefficient embedding is read from a single packed spectrum.
Each of the other embeddings can occur with arbitrary multiplicities. -/
def SamePacked (u v : Multiset K) : Prop :=
  ∃ (s : ℕ) (Γ : Type) (T : Spectrum.Tag (Fin s) K Γ)
    (i : Fin s) (B D : Fin s → Multiset K),
    T.IsUnitAt B ∧ T.IsUnitAt D ∧ Spectrum.pack T.a B = Spectrum.pack T.a D ∧
    B i = u ∧ D i = v

theorem unpack {u v : Multiset K} (h : SamePacked u v) : u = v := by
  obtain ⟨s, Γ, T, i, B, D, hb, hd, e, rfl, rfl⟩ := h
  exact congrFun (T.recover hb hd e) i

def Common (Y Z : Matrix (Fin r) (Fin r) K) : Prop :=
  SameOrbit Y Z ∨ SamePacked Y.charpoly.roots Z.charpoly.roots

theorem compare_roots [Infinite K]
    {L L' : Type*} [Field L] [Field L']
    (i : L →+* K) (j : L' →+* K) {Y : Matrix (Fin r) (Fin r) L}
    {Z : Matrix (Fin r) (Fin r) L'}
    (data : Common (Y.map i) (Z.map j)) :
    (Y.charpoly.map i).roots = (Z.charpoly.map j).roots := by
  rcases data with ⟨n, G, O, C, cent, ⟨a⟩, ⟨b⟩⟩ | d
  · exact congrArg Polynomial.roots (compare_over_fields i j cent a b)
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  exact unpack d

theorem compare_polynomials [Infinite K] [IsAlgClosed K]
    {L L' : Type*} [Field L] [Field L']
    (i : L →+* K) (j : L' →+* K) {Y : Matrix (Fin r) (Fin r) L}
    {Z : Matrix (Fin r) (Fin r) L'}
    (data : Common (Y.map i) (Z.map j)) :
    Y.charpoly.map i = Z.charpoly.map j := by
  have a := (IsAlgClosed.splits _).eq_prod_roots_of_monic (Y.charpoly_monic.map i)
  have b := (IsAlgClosed.splits _).eq_prod_roots_of_monic (Z.charpoly_monic.map j)
  rw [compare_roots i j data] at a
  exact a.trans b.symm

#print axioms unpack
#print axioms compare_roots
#print axioms compare_polynomials
end OrbitFactor
