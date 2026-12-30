import StratumRanks
/-! The four correction terms in one weight and two adjacent total degrees.
    All dimensions are for a fixed normalized Frobenius root.
    Incoming and outgoing ranks are indexed by their source column. -/
set_option autoImplicit false
namespace StratumRanks

variable (inside outside c h : ℤ → ℤ)
    (f g l k u : ℤ → ℤ)

def page (inside outside c h : ℤ → ℤ) : Prop :=
  ∀ r, h r = c r - inside (r-1) - outside r

/-- The four rank drops, retaining the error terms at the two neighbours. -/
theorem four (r z : ℤ)
    (pg : page inside outside c h) (difference : c r - c (r+2) = z)
    (left : inside (r-1) - inside (-r-1) = f r + k r)
    (left' : inside (-r-1) - inside (r+1) = g (r+1))
    (right : outside r - outside (-(r+1)-1) = l (r+1))
    (right' : outside (-(r+1)-1) - outside (r+2) = f (r+2) + u (r+2)) :
    h r - h (r+2) = z - (f r + k r) - g (r+1) - l (r+1) - (f (r+2) + u (r+2)) := by
  have e := pg (r+2)
  rw [show r+2-1 = r+1 by omega] at e
  linarith only [pg r, e, difference, left, left', right, right']

/-- When all three rows are pure the kernel corrections disappear. -/
theorem pure_four (r z : ℤ)
    (pg : page inside outside c h) (difference : c r - c (r+2) = z)
    (left : inside (r-1) - inside (-r-1) = f r)
    (left' : inside (-r-1) - inside (r+1) = g (r+1))
    (right : outside r - outside (-(r+1)-1) = l (r+1))
    (right' : outside (-(r+1)-1) - outside (r+2) = f (r+2)) :
    h r - h (r+2) + f r + g (r+1) + l (r+1) + f (r+2) = z := by
  have e := four inside outside c h f g l (fun _ ↦ 0) (fun _ ↦ 0) r z pg
    difference (by simpa using left) left' right (by simpa using right')
  linarith

theorem zero_column (r : ℤ) (D : ℤ → ℤ) (e : r = 0) :
    D (r-1) - D (-r-1) = 0 := by simp [e]

#print axioms four
#print axioms pure_four
#print axioms zero_column
end StratumRanks
