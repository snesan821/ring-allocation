import EdgeTail

namespace RingGap
noncomputable section
open Finset Real
variable {n H m : ℕ} [NeZero n] [NeZero H] {K e : ℝ}

theorem window_count (N K e : ℝ) (hn : 1 ≤ N) (hk : 1 ≤ K)
    (he : e ≤ 1) (hb : 4 ≤ e*K) :
    ∃ m : ℕ, e*N*K^2 ≤ 4*m ∧ ((2*m:ℕ):ℝ) ≤ e*N*K^2 ∧ e*N*K^2 ≤ N*K^2 := by
  have hp := mul_le_mul hb (one_le_mul_of_one_le_of_one_le hn hk)
    zero_le_one (by linarith)
  have ht : 4 ≤ e*N*K^2 := by linarith only [hp]
  let m := ⌊e*N*K^2/2⌋₊
  have hl : (m:ℝ) ≤ e*N*K^2/2 := Nat.floor_le (by linarith)
  have hu := Nat.lt_floor_add_one (e*N*K^2/2)
  refine ⟨m,by unfold m; linarith,by push_cast; linarith,?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by linarith) he) (sq_nonneg _)

private theorem sqrt_price {N L m K : ℝ}
    (hn : 1 ≤ N) (hl : 1 ≤ L) (hk : 1 ≤ K) (hm : 0 ≤ m) (hb : m ≤ N*K^2) :
    80003*sqrt (262145*N*(10^32*L)*L)*sqrt m ≤ 10^25 * N*K*L := by
  have np : 0 < N := by linarith
  have kp : 0 < K := by linarith
  have lp : 0 < L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hm]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ N*L^2 by positivity),
    show 0 ≤ N^2*K^2*L^2 by positivity]

theorem disagreement_scale (hn : 3 ≤ n) (hk : 1 ≤ K)
    (long : Long n H ⌈(n:ℝ)*K^2⌉₊) (hm : ((2*m:ℕ):ℝ) ≤ n*K^2) :
    ∑ j ∈ range (2*m), coupled (start H n) j losses ≤
      10^27*(n:ℝ)^2*K*(2+2*log K) := by
  let M := ⌈(n:ℝ)*K^2⌉₊
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hb : 2*m ≤ M := Nat.cast_le.mp (hm.trans (Nat.le_ceil _))
  have ht := slow_from_tails hn long.len (by linarith only [logT_one n M])
    (close hn long) hb
  have hu := ht.trans (sqrt_price np (logT_one n M) hk (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr (show m ≤ 2*m by omega)).trans hm))
  have hv := drift_cov (n := n) H (2*m)
  rw [div_le_iff₀ (by positivity)] at hv
  have hd : sqM (start H n) - sqM (later (start H n) (2*m)) ≤ 1 := by
    apply (sq_debit _ _).trans
    have hp := NeZero.pos H
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (long.mono hb).debit
  have hp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le np hk)
    (logT_one n M)
  have hs : logT n M ≤ 2 + 2*log K := elapsed_threshold n hk
  linarith only [hv,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (n:ℝ)) (zero_le_one.trans hk)),np]

end
end RingGap
