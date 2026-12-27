import Sums

namespace RingGap
noncomputable section
open Real
variable {n : ℕ} [NeZero n]

def logN (n : ℕ) := 1 + log n

theorem logN_one (n : ℕ) [NeZero n] : 1 ≤ logN n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact le_add_of_nonneg_right (log_nonneg hp)

theorem logN_two (n : ℕ) [NeZero n] : log (2*n) ≤ logN n := by
  have hp := NeZero.pos n
  rw [log_mul (by norm_num) (by positivity)]
  exact add_le_add (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) le_rfl

def unitRate (n : ℕ) := (sqrt n * logN n)⁻¹

theorem rate_ok (n : ℕ) [NeZero n] : 0 < unitRate n ∧ unitRate n ≤ 1 := by
  have h : 1 ≤ sqrt n := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast NeZero.pos n)
  have hp := one_le_mul_of_one_le_of_one_le h (logN_one n)
  exact ⟨inv_pos.mpr (by linarith),inv_le_one_of_one_le₀ hp⟩

theorem counted (hn : 3 ≤ n) (m : ℕ) (E : Avg (State n)) {c : ℝ}
    (costs : E (cost budget m) ≤ c*n*logN n^3) :
    E (fun x => chain m x gap) ≤ E (meanRange m) + 2*(1+c)*sqrt n*logN n^2 := by
  obtain ⟨h,h'⟩ := rate_ok n
  have ha := E.mono (fun x => event_bound hn m x h h')
  rw [Avg.scale,Avg.add,Avg.scale,Avg.scale,Avg.add,Avg.const,Avg.scale] at ha
  have hp := NeZero.pos n
  have hl : 0 < logN n := by linarith [logN_one n]
  have he : unitRate n ^ 2 * (c*n*logN n^3) = c * logN n := by
    unfold unitRate
    rw [mul_inv, mul_pow,inv_pow,sq_sqrt (by positivity)]
    field_simp
  have hf : unitRate n * (2*(1+c)*sqrt n*logN n^2) = 2*(1+c)*logN n := by
    unfold unitRate
    field_simp
  apply le_of_mul_le_mul_left _ h
  rw [mul_add,hf]
  linarith only [ha,he,logN_two n,mul_le_mul_of_nonneg_left costs (sq_nonneg (unitRate n))]

-- Finite block assumptions. For large uniform time averages the first
-- inequality is the only stationarity comparison needed in the reduction.
def Ready (n k : ℕ) [NeZero n] (d : ℕ) (C : ℝ) : Prop :=
  ∃ (m : ℕ) (E : Avg (State n)), m ≤ n^d ∧
    E (fun x => chain k x gap) + E gap ≤ 2 * E (fun x => chain m x gap) + C ∧
    E (meanRange m) ≤ C ∧ allowance E m (C*n*logN n^2)

theorem ready_bound (hn : 3 ≤ n) {k d : ℕ} {C : ℝ} (hc : 1 ≤ C)
    (h : Ready n k d C) :
    P^[k] gap (0 : State n) ≤
      (3*C + 4*(1+32768*C*(1+d))) * sqrt n * (1+log n)^2 := by
  obtain ⟨m,E,hm,havg,hmean,hi⟩ := h
  have h1 := logN_one n
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have h3 : 1 ≤ C*n*logN n^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc h2) (one_le_pow₀ h1)
  have hm' : 1 + log m ≤ (1+(d:ℝ))*logN n := by
    by_cases hz : m = 0
    · rw [hz,Nat.cast_zero,log_zero,add_zero]
      exact one_le_mul_of_one_le_of_one_le (by simp) h1
    have h4 := log_le_log (show (0:ℝ) < m by positivity)
      (show (m:ℝ) ≤ (n:ℝ)^d by exact_mod_cast hm)
    rw [log_pow] at h4
    unfold logN
    linarith [log_nonneg h2, Nat.cast_nonneg (α := ℝ) d]
  have hcost : E (cost budget m) ≤ (32768*C*(1+d))*n*logN n^3 := by
    refine (sum_reverse hn h3 hi).trans ?_
    have h4 : 0 ≤ 32768*(C*n*logN n^2) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hm' h4]
  have hs : 1 ≤ sqrt n := by simpa using sqrt_le_sqrt h2
  have hu := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ (n := 2) h1)
  change _ ≤ _ * _ * logN n ^ 2
  linarith only [sand_avg E k,havg,hmean,counted hn m E hcost,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ C by linarith)]

theorem nearRoot_of_blocks (d : ℕ) (C : ℝ) (hc : 1 ≤ C)
    (h : ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ k, Ready n k d C) : NearRoot := by
  have : 0 < C := by linarith
  exact ⟨3*C+4*(1+32768*C*(1+d)),by positivity,fun n _ hn k => ready_bound hn hc (h n hn k)⟩

end
end RingGap
