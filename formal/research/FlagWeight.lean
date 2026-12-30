import FlagMoments

/-! Evaluation of the weight polynomial against the coefficient distribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DworkFlag

def sqSum (z : ℚ) := z*(z+1)*(2*z+1)/6
def cubeSum (z : ℚ) := z^2*(z+1)^2/4
def fourthSum (z : ℚ) := z*(z+1)*(2*z+1)*(3*z^2+3*z-1)/30
def V (m z : ℚ) := m*z*(z+1)/2-sqSum z
def K (m z : ℚ) := m^2*V m z - 6*(m^2*sqSum z - 2*m*cubeSum z + fourthSum z)

theorem variance_eval (m : ℚ) (k : ℕ) : variance m k = V m k := by
  induction k with
  | zero => simp [V,variance,sqSum]
  | succ k ih =>
    rw [variance,ih,Nat.cast_succ]
    unfold V sqSum stepVar
    ring

theorem cumulant_eval (m : ℚ) (k : ℕ) : cumulant m k = K m k := by
  induction k with
  | zero => simp [K,V,cumulant,sqSum,cubeSum,fourthSum]
  | succ k ih =>
    rw [cumulant,ih,Nat.cast_succ]
    unfold K V sqSum cubeSum fourthSum stepVar
    ring

def weight (m y : ℚ) :=
  (y+1)*(y+2)*(y+3)*(m-2-y)*(m-3-y)*(m-4-y)

def Q (m x : ℚ) := weight m (x-1) - 2*weight m (x-2) + weight m (x-3)

def factored (m : ℚ) :=
  (m-4)*(m-3)*(m-2)*(m-1)*(m+1)*(3*m^2+3*m+2)

def coef2 (m : ℚ) := (9*(m-1)^2-6)*m^2
def coef0 (m : ℚ) := 3/8*(m-1)^2*(4-(m-1)^2)*m^4

theorem centered_weight (m x : ℚ) (k : ℕ) (hm : m = (k:ℚ)+1) :
    m^4 * Q m x =
    -30 * (center m k x)^4 + coef2 m * (center m k x)^2 +
    0 * (center m k x)^1 + coef0 m := by
  subst m
  unfold Q weight coef2 coef0 center
  ring

theorem finish_eval (m : ℚ) :
    -30 * (3*(V m (m-1))^2 + K m (m-1)) +
     coef2 m * V m (m-1) + coef0 m = -m*factored m/8 := by
  unfold K
  unfold V sqSum cubeSum fourthSum coef2 coef0 factored
  ring

theorem coefficient (m : ℚ) (k : ℕ) (hm : m = (k:ℚ)+1) :
    m^4 * avg m k (Q m) = m^(k+1)*(-m*factored m/8) := by
  have h : m^4 * avg m k (Q m) = avg m k (fun x => m^4*Q m x) := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,combine m k (-30) (coef2 m) 0 (coef0 m) _ (fun x => centered_weight m x k hm)]
  have hk : (k:ℚ) = m-1 := by linarith
  rw [fourth,second,variance_eval,cumulant_eval,hk,← finish_eval]
  ring

end DworkFlag
#print axioms DworkFlag.variance_eval
#print axioms DworkFlag.cumulant_eval
#print axioms DworkFlag.centered_weight
#print axioms DworkFlag.coefficient
