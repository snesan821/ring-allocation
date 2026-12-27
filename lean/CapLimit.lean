import CapContract

namespace RingGap.Fit
noncomputable section
open Finset Filter Topology
set_option exponentiation.threshold 900
variable {n R : ℕ} [NeZero n] {μ : Weights (State n)} {K t : ℝ}

theorem contract (s : Invariant μ) (h : Window n R t K) (m : ℕ) (hh : dyad K m ≤ top t) :
    (2+bonus)*μ.mean (reward R K (dyad K m)) ≤
      (1+bonus/4)*μ.mean (reward (2*R) (K/jump) (2*dyad K m)) +
      (bonus*4)*((m:ℝ)+1)*(10^650/t^2) := by
  have hk := zero_le_one.trans h.large
  have hb := hk.trans (dyad_lower hk m)
  have hj := (show (0:ℝ) ≤ 2 by norm_num).trans jump_ge
  refine le_of_tendsto_of_tendsto ((empirical_tendsto s (reward_test R hk hb)).const_mul _)
    (((empirical_tendsto s (reward_test (2*R) (div_nonneg hk hj)
      (show 0 ≤ 2*dyad K m by positivity))).const_mul _).add_const _) ?_
  filter_upwards [eventually_long n ⌈(n:ℝ)*(t^37)^2⌉₊] with k hl
  exact finite_contract h m hh hl

theorem terminal (s : Invariant μ) (h : Window n R t K) (m j : ℕ)
    (hh : dyad K m ≤ top t) (hj : bottom t * jump^j ≤ K) (hr : R ≤ 4^j) :
    μ.mean (reward R K (dyad K m)) ≤ 12*((m:ℝ)+1)*R*price (top t) := by
  have hk : 0 < K := by linarith only [h.large]
  have hb := hk.le.trans (dyad_lower hk.le m)
  have ht : μ.mean (reward R K (dyad K m)) ≤
      4*∑ i ∈ range (m+1), dyad K i^2 * prob μ R (dyad K i) := by
    refine le_of_tendsto_of_tendsto (empirical_tendsto s (reward_test R hk.le hb))
      ((tendsto_finsetSum _ fun i _ =>
        (empirical_tendsto s (heavy_test 0 R (dyad K i))).const_mul (dyad K i^2)).const_mul 4) ?_
    filter_upwards with k
    simp_rw [← Avg.scale]
    rw [← Avg.sum,← Avg.scale]
    apply Avg.mono
    intro x
    exact dyad_cover hk m (vol_pos 0 R x) (fun i => heavy 0 R (dyad K i) x)
      (fun i => (heavy_unit _ _ _ _).1) (fun _ _ hx _ => ite_eq_left hx)
  have he (i) (hi : i ∈ range (m+1)) :
      dyad K i^2 * prob μ R (dyad K i) ≤ 3*R*price (top t) := by
    have hu := dyad_lower hk.le i
    have hl := (dyad_mono hk.le (Nat.le_of_lt_succ (mem_range.mp hi))).trans hh
    exact (block_bound s { h with lo := h.lo.trans hu, hi := hl } j
      (hj.trans hu) hr).trans (mul_le_mul_of_nonneg_left (price_mono (hk.trans_le hu) hl)
        (by positivity))
  have hs := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hs
  linarith only [ht,hs]

end
end RingGap.Fit
