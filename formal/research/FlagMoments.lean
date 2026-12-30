import FlagMass

/-! The centered moments through order four with no probabilistic hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DworkFlag
open Finset

def center (m : ℚ) (k : ℕ) (x : ℚ) := m*x - k*(k+1:ℚ)/2

def moment (m : ℚ) (k : ℕ) (r : ℕ) :=
  avg m k (fun x => (center m k x)^r)

def stepVar (m j : ℚ) := j*(m-j)

def variance (m : ℚ) : ℕ → ℚ
| 0 => 0
| k+1 => variance m k + stepVar m (k+1)

def cumulant (m : ℚ) : ℕ → ℚ
| 0 => 0
| k+1 => cumulant m k + stepVar m (k+1) * (m^2-6*stepVar m (k+1))

theorem combine (m : ℚ) (k : ℕ) (a b c d : ℚ) (f : ℚ → ℚ)
    (hf : ∀ x, f x = a*(center m k x)^4 + b*(center m k x)^2 +
          c*(center m k x)^1 + d) :
    avg m k f =
      a*moment m k 4+b*moment m k 2+c*moment m k 1+d*m^(k+1) := by
  unfold moment avg
  rw [← total m k]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hf]
  ring

theorem first (m : ℚ) (k : ℕ) : moment m k 1 = 0 := by
  induction k with
  | zero => simp [moment,center]
  | succ k ih =>
    unfold moment
    rw [avg_step]
    apply Eq.trans (combine m k 0 0 m 0 _ ?_)
    · rw [ih]
      ring
    intro x
    simp only [center,Nat.cast_succ]
    ring

theorem second (m : ℚ) (k : ℕ) :
    moment m k 2 = m^(k+1)*variance m k := by
  induction k with
  | zero => simp [moment,center,variance]
  | succ k ih =>
    unfold moment
    rw [avg_step]
    apply Eq.trans (combine m k 0 m 0 (m*stepVar m (k+1)) _ ?_)
    · rw [ih,variance,pow_succ m (k+1)]
      ring
    intro x
    simp only [center,stepVar,Nat.cast_succ]
    ring

theorem quartic_shift (m j z : ℚ) :
    (m-j)*(z-j)^4+j*(z+(m-j))^4 =
      m*z^4+6*m*stepVar m j*z^2+4*m*stepVar m j*(m-2*j)*z^1+
       m*stepVar m j*(m^2-3*stepVar m j) := by
  unfold stepVar
  ring

theorem fourth (m : ℚ) (k : ℕ) :
    moment m k 4 = m^(k+1)*(3*(variance m k)^2 + cumulant m k) := by
  induction k with
  | zero => simp [moment,center,variance,cumulant]
  | succ k ih =>
    let j := (k:ℚ)+1
    let v := stepVar m j
    unfold moment
    rw [avg_step]
    apply Eq.trans (combine m k m (6*m*v) (4*m*v*(m-2*j)) (m*v*(m^2-3*v)) _ ?_)
    · rw [ih,variance,cumulant,first,second,pow_succ m (k+1)]
      dsimp [v,j]
      ring
    intro x
    have t : center m (k+1) x = center m k x - j := by
      simp only [center,Nat.cast_succ,j]
      ring
    have u : center m (k+1) (x+1) = center m k x + (m-j) := by
      simp only [center,Nat.cast_succ,j]
      ring
    rw [t,u]
    exact quartic_shift m j (center m k x)

end DworkFlag
#print axioms DworkFlag.first
#print axioms DworkFlag.second
#print axioms DworkFlag.fourth
