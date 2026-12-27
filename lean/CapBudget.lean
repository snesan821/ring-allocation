import DyadCover

namespace RingGap.Fit
noncomputable section
open Finset
variable {n R : ℕ} [NeZero n] {K : ℝ}

def reward (R : ℕ) (K B : ℝ) (x : State n) := cap K B (vol 0 R x)^2

theorem vol_pos (i : Fin n) (r : ℕ) (x : State n) : 0 ≤ vol i r x :=
  (down_pos _ _ _).trans (down_vol _ _ _)

theorem reward_test (R : ℕ) {K B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) :
    Test (B^2) (reward (n := n) R K B) := by
  refine ⟨fun x => sq_nonneg _,fun x => pow_le_pow_left₀
    (cap_bounds hk hb (vol_pos _ _ x)).1 (min_le_right _ _) 2,fun x c => ?_⟩
  change reward R K B (shift x c) = _
  rw [reward,reward,vol_shift]

theorem cap_funds (hr : 0 < R) (hk : 0 < K) (m : ℕ) (x : State n)
    (h : R*threshold R (dyad K m)/64 ≤ vol 0 R x) :
    dyad K m ≤ jump * cap (K/jump) (2*dyad K m) (vol 0 (2*R) x) := by
  have ht := threshold_eq hr (dyad K m)
  have hx : vol 0 R x ≤ vol 0 (2*R) x := by
    rw [two_mul,vol_add]
    exact le_add_of_nonneg_right (vol_pos _ _ _)
  have hh := dyad_lower hk.le m
  rw [cap,mul_min_of_nonneg _ _ (show 0 ≤ jump by linarith only [jump_ge])]
  apply le_min
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (show 0 ≤ jump by linarith only [jump_ge]))
    unfold jump
    linarith only [ht,h,hx,hh,hk]
  unfold jump
  linarith only [hh,hk]

theorem pay_heavy (hr : 0 < R) (hk : 0 < K) (m : ℕ) (x : State n) :
    ∑ j ∈ range (m+1), dyad K j^2 * heavy 0 R (R*threshold R (dyad K j)/64) x ≤
      (2*jump^2)*reward (2*R) (K/jump) (2*dyad K m) x := by
  let f := fun j => dyad K j^2 * heavy 0 R (R*threshold R (dyad K j)/64) x
  have hs (l : ℕ) : ∑ j ∈ range (l+1), f j ≤ 2*dyad K l^2 := by
    refine le_trans ?_ (dyad_squares K l)
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (sq_nonneg _) (heavy_unit _ _ _ _).2
  change ∑ j ∈ range (m+1), f j ≤ _
  induction m with
  | zero =>
    rw [Nat.zero_add,sum_range_one]
    unfold f heavy
    split
    next h =>
      have ht := pow_le_pow_left₀ (hk.le.trans (dyad_lower hk.le 0)) (cap_funds hr hk 0 x h) 2
      unfold reward
      linarith only [ht,sq_nonneg (dyad K 0)]
    rw [mul_zero]
    unfold reward; positivity
  | succ m ih =>
    by_cases h : R*threshold R (dyad K (m+1))/64 ≤ vol 0 R x
    · have ht := pow_le_pow_left₀ (hk.le.trans (dyad_lower hk.le (m+1)))
        (cap_funds hr hk (m+1) x h) 2
      unfold reward
      linarith only [ht,hs (m+1)]
    rw [sum_range_succ,show f (m+1) = 0 by simp [f,heavy,h],add_zero]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold reward
    have hp := hk.le.trans (dyad_lower hk.le m)
    apply pow_le_pow_left₀ (le_min (plus_pos _ _) (by positivity))
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (dyad_mono hk.le (Nat.le_succ _))
      (by norm_num))

end
end RingGap.Fit
