import Forget

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open Real
variable {H : ℕ} [NeZero H]

theorem horizon_log (n : ℕ) [NeZero n] : logN (n^3100) ≤ 3100 * logN n := by
  rw [logN,logN,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  linarith

theorem elapsed_log (n : ℕ) [NeZero n] : logT n (n^3100) ≤ 3100 * logN n :=
  (logT_le n _).trans (horizon_log n)

theorem horizon_tail (hn : 3 ≤ n) (long : Long n H (n^3100)) {m : ℕ} (hm : m ≤ n^3100) :
    after (start H n) m (tails ((n:ℝ)^2)) ≤ 3100 * 10^32 := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h2 : (n:ℝ)*((n:ℝ)^2)^2 ≤ ((n^3100:ℕ):ℝ) := by
    rw [Nat.cast_pow,← pow_mul,mul_comm,← pow_succ]
    exact pow_le_pow_right₀ h1 (by decide)
  have ht := close hn long m hm _ (one_le_pow₀ h1) h2
  have hl : logT n (n^3100) ≤ 3100 * (n:ℝ) := by
    refine (elapsed_log n).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [logN]
    linarith only [log_le_sub_one_of_pos (show 0 < (n:ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

theorem memory (hn : 3 ≤ n) (long : Long n H (n^3100)) :
    ∃ m < n^3100, start H n (meanRange m) ≤ 10^45 := by
  obtain ⟨m,hm,hd⟩ := good_count (n := n) H (d := 2317) (by decide)
  refine ⟨m,hm,?_⟩
  have h := tandem_cutoff hn H m (hm.le.trans long.len)
  linarith only [h,hd,horizon_tail hn long hm.le]

theorem polynomial_cost (hn : 3 ≤ n) (long : Long n H (n^3100))
    (m : ℕ) (hm : m ≤ n^3100) :
    allowance (start H n) m (10^45*n*logN n^2) := by
  have h : 1 ≤ 10^32*logT n (n^3100) := by linarith only [logT_one n (n^3100)]
  have ht := (both_cost hn h (close hn long) m hm).2
  intro k hk
  refine (ht k hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh := pow_le_pow_left₀ (show 0 ≤ logT n (n^3100) by linarith only [logT_one n (n^3100)])
    (elapsed_log n) 2
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (logN n))]

end
end RingGap
