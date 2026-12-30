import PrimeParity

/-! A discrepancy bound for the parity sum of the von Mangoldt function. -/
noncomputable section
set_option autoImplicit false
namespace ParityPrime

lemma log_pos_fac (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

theorem even_mass (m : ℕ) :
    mass (2*m) = Real.log (m.centralBinom : ℝ) := by
  have fac : (2*m).factorial = m.centralBinom * m.factorial * m.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [show 2*m-m=m by omega] using
      (Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)).symm
  have hc : (m.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero m
  rw [mass_identity, Nat.mul_div_cancel_left m (by decide : 0 < 2), fac, Nat.cast_mul,
    Nat.cast_mul, Real.log_mul (mul_ne_zero hc (log_pos_fac _)) (log_pos_fac _),
    Real.log_mul hc (log_pos_fac _)]
  ring

theorem odd_mass (m : ℕ) :
    mass (2*m+1) = mass (2*m) + Real.log (2*(m:ℝ)+1) := by
  rw [mass_identity, mass_identity, show (2*m+1)/2=2*m/2 by omega, Nat.factorial_succ,
    Nat.cast_mul, Real.log_mul (by positivity) (log_pos_fac _)]
  push_cast
  ring

theorem even_bounds (m : ℕ) :
    2*(m:ℝ)*Real.log 2 - Real.log (2*(m:ℝ)+1) ≤ mass (2*m) ∧
    mass (2*m) ≤ 2*(m:ℝ)*Real.log 2 := by
  have c : 0 < (m.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  have l : (4:ℝ)^m ≤ (2*(m:ℝ)+1)*(m.centralBinom:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have h : (m.centralBinom:ℝ) ≤ (4:ℝ)^m := by exact_mod_cast Nat.centralBinom_le_four_pow m
  have q : Real.log ((4:ℝ)^m) = 2 * (m:ℝ) * Real.log 2 := by
    rw [Real.log_pow, show (4:ℝ)=2*2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    ring
  have lo := Real.log_le_log (by positivity) l
  rw [Real.log_mul (by positivity) c.ne', q] at lo
  rw [even_mass]
  exact ⟨by linarith, q ▸ Real.log_le_log c h⟩

theorem int_bounds (n : ℕ) :
    (n:ℝ)*Real.log 2 - Real.log ((n:ℝ)+1) ≤ mass n ∧
        mass n ≤ (n:ℝ)*Real.log 2 + Real.log ((n:ℝ)+1) := by
  have p := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨m,hm⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2, by omega⟩
  obtain ⟨lo,hi⟩ := even_bounds m
  have a := Real.log_nonneg (show (1:ℝ) ≤ 2*(m:ℝ)+1 by simp)
  rcases hm with rfl | rfl
  · push_cast
    exact ⟨lo, by linarith⟩
  · rw [odd_mass]
    push_cast
    have l := Real.log_le_log (by norm_num : (0:ℝ)<2)
          (show (2:ℝ) ≤ 2*(m:ℝ)+1+1 by linarith [(Nat.cast_nonneg (α := ℝ) m)])
    have u := Real.log_le_log (by positivity : (0:ℝ)<2*(m:ℝ)+1)
          (show 2*(m:ℝ)+1 ≤ 2*(m:ℝ)+1+1 by linarith)
    constructor <;> linarith

theorem real_bounds {y : ℝ} (hy : 0 ≤ y) :
    |mass ⌊y⌋₊ - y * Real.log 2| ≤ Real.log (2*(y+1)) := by
  obtain ⟨lo,hi⟩ := int_bounds ⌊y⌋₊
  have p := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have q := Real.log_le_log (by positivity) (add_le_add_left (Nat.floor_le hy) 1)
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le hy) p
  have h' := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le p
  rw [Real.log_mul (by norm_num) (by positivity), abs_le]
  constructor <;> linarith

#print axioms even_mass
#print axioms odd_mass
#print axioms int_bounds
#print axioms real_bounds
end ParityPrime
