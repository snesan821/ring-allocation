import EdgeScales

namespace RingGap.Fit
noncomputable section
open Finset Filter
set_option exponentiation.threshold 900
variable {n : ℕ} [NeZero n] {μ : Weights (State n)}

theorem large_test (K : ℝ) (i : Fin n) : Test 1 (large K i) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x c => ?_⟩
  · unfold large; split <;> norm_num
  · unfold large; split <;> norm_num
  · change large K i (shift x c) = _
    simp [large,slope,load,shift]; rfl

theorem above_cap (s : Invariant μ) {K : ℝ} (hk : 0 < K) (i : Fin n) :
    (2*K)^2*μ.mean (large (2*K) i) ≤ 4*μ.mean (reward 1 K (dyad K 0)) := by
  refine le_of_tendsto_of_tendsto ((empirical_tendsto s (large_test _ _)).const_mul _)
    ((empirical_tendsto s (reward_test _ hk.le (hk.le.trans (dyad_lower hk.le 0)))).const_mul _)
    (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← start_rotate i (reward 1 K (dyad K 0)),← Avg.scale,← Avg.scale]
  apply Avg.mono
  intro x
  rw [reward,vol_turn,zero_add]
  simp [vol,site,dyad,large]
  split
  next h =>
    rw [cap,plus,min_eq_right (le_trans (by linarith : K ≤ |slope i x|-K) (le_max_left _ _))]
    linarith
  positivity

theorem above_fourth (s : Invariant μ) {K : ℝ} (hk : 0 < K) (i : Fin n) :
    K^2*(K^2*μ.mean (large K i)) ≤ 10^10 * (n:ℝ)^6 := by
  refine le_of_tendsto (((empirical_tendsto s (large_test _ _)).const_mul _).const_mul _)
    (Eventually.of_forall fun k => ?_)
  have ht : start (k+1) n (fun x => gap2 x ^ 2) ≤ 10^10 * (n:ℝ)^6 :=
    shifted_fourth (n := n) (H := k+1) (Nat.zero_le _)
  rw [← Avg.scale,← Avg.scale]
  refine le_trans (Avg.mono _ ?_) ht
  intro x
  unfold large gap2
  split
  next h =>
    have he : |slope i x| ≤ gap x :=
      abs_sub_le_iff.mpr ⟨pair_le_gap x i (i+1), pair_le_gap x (i+1) i⟩
    rw [mul_one,← sq]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hk.le (h.le.trans he) 2) 2
  simp only [mul_zero]; positivity

omit [NeZero n] in
theorem small_ring (j : ℕ) (h : (n:ℝ) ≤ scale j) :
    10^10*(n:ℝ)^6 ≤ cutoff j^2*decay^j := by
  have ht := scale_one j
  have hd := decay_lower (show (2:ℝ)^j ≤ scale j by linarith only [scale_lower j,ht])
  have hh := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) h 6) hd
    zero_le_one (by positivity)
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 8 ≤ 44))
    (pow_nonneg decay_pos.le j)
  unfold cutoff initial
  linarith only [hh,hp,mul_nonneg (pow_nonneg (zero_le_one.trans ht) 44)
    (pow_nonneg decay_pos.le j)]

theorem edge_decay (hn : 3 ≤ n) (s : Invariant μ) (i : Fin n) (j : ℕ) :
    cutoff j^2*μ.mean (large (cutoff j) i) ≤
      10^712*((j:ℝ)+1)^2*decay^j := by
  rcases lt_or_ge (7*2^j) n with hr|hr
  · have hi := iterate s hn (scale_one j) j j 0 (37*j+1) (R := 1) (by omega)
      (by decide) (by rw [mul_one]; exact Nat.pow_le_pow_left (by decide) _)
      (by simpa using hr) (by simpa using scale_lower j) (scale_room j).1 (scale_room j).2
    push_cast at hi
    have hh := mul_le_mul_of_nonneg_left (price_scale j)
      (show 0 ≤ decay^j * (12*(37*(j:ℝ)+1)) from mul_nonneg (pow_nonneg decay_pos.le _)
        (by positivity))
    have hk : 0 < initial (scale j) := by
      have ht := cutoff_pos j
      unfold cutoff at ht
      linarith only [ht]
    refine (above_cap s hk i).trans ?_
    have hp := pow_nonneg decay_pos.le j
    linarith only [hi,hh,hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hp,
      mul_nonneg (sq_nonneg (j:ℝ)) hp]
  have ht := small_ring (n := n) j
    (le_trans (by exact_mod_cast hr : (n:ℝ) ≤ 7*2^j) (scale_lower j))
  have hh := le_of_mul_le_mul_left ((above_fourth s (cutoff_pos j) i).trans ht)
    (pow_pos (cutoff_pos j) 2)
  exact hh.trans (le_mul_of_one_le_left (pow_nonneg decay_pos.le _)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))))

end
end RingGap.Fit
