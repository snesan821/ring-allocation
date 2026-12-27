import CapIteration

namespace RingGap.Fit
noncomputable section
open Real
set_option exponentiation.threshold 900

def scale (j : ℕ) : ℝ := 7*((2:ℝ)^100)^j
def initial (t : ℝ) := 10^140*t^22
def cutoff (j : ℕ) := 2*initial (scale j)
def ratio : ℝ := ((2:ℝ)^100)^22

theorem ratio_gt : 1 < ratio :=
  one_lt_pow₀ (one_lt_pow₀ (by norm_num) (by decide)) (by decide)

theorem scale_lower (j : ℕ) : 7*(2:ℝ)^j ≤ scale j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

theorem scale_one (j : ℕ) : 1 ≤ scale j := by
  linarith only [scale_lower j,one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)]

theorem cutoff_pow (j : ℕ) : cutoff j = cutoff 0 * ratio^j := by
  simp only [cutoff,initial,scale,ratio,pow_zero,mul_one,mul_pow]
  rw [pow_right_comm ((2:ℝ)^100) j 22]
  ring

theorem cutoff_pos (j : ℕ) : 0 < cutoff j := by
  have ht := zero_lt_one.trans_le (scale_one j)
  unfold cutoff initial
  positivity

theorem price_scale (j : ℕ) : price (top (scale j)) ≤ 10^706*((j:ℝ)+1) := by
  unfold price top scale
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7),Nat.cast_nonneg (α := ℝ) j,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) j)]

theorem scale_room (j : ℕ) :
    bottom (scale j)*jump^j*jump^j ≤ initial (scale j) ∧
    dyad (initial (scale j)) 0 * 2^j ≤ top (scale j) := by
  have hp := zero_lt_one.trans_le (scale_one j)
  constructor
  · have h1 : jump^j * jump^j ≤ scale j := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by unfold jump; positivity)
        (by norm_num [jump] : jump*jump ≤ (2:ℝ)^100) j).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
    rw [mul_assoc (bottom (scale j)),initial,show 22 = 21+1 from rfl,pow_succ (scale j),← mul_assoc (10^140:ℝ)]
    exact mul_le_mul_of_nonneg_left h1 (by unfold bottom; positivity)
  rw [dyad,pow_zero,one_mul,top,show 23 = 22+1 from rfl,pow_succ (scale j),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [scale_lower j,hp])
    (by unfold initial; positivity)

end
end RingGap.Fit
