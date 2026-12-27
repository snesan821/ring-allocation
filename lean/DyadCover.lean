import Capped

namespace RingGap.Fit
noncomputable section
open Finset
variable {n R : ℕ} [NeZero n] {K x : ℝ}

theorem pick_scale (hk : 0 < K) (m : ℕ) (hx : K < x) :
    ∃ j ≤ m, dyad K j ≤ x ∧ min x (dyad K m) ≤ 2*dyad K j := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simpa [dyad] using hx.le,by
      simp only [dyad,pow_zero,one_mul]; linarith only [min_le_right x K,hk]⟩
  | succ m ih =>
    rcases le_total (dyad K (m+1)) x with h|h
    · refine ⟨m+1,le_rfl,h,?_⟩
      linarith only [min_le_right x (dyad K (m+1)),dyad_lower hk.le (m+1),hk]
    rcases le_total (dyad K m) x with hh|hh
    · rw [dyad_succ] at h
      exact ⟨m,by omega,hh,(min_le_left _ _).trans h⟩
    obtain ⟨j,hj,h1,h2⟩ := ih
    rw [min_eq_left hh] at h2
    exact ⟨j,by omega,h1,(min_le_left _ _).trans h2⟩

def threshold (R : ℕ) (M : ℝ) := M/(10^8*R)

theorem threshold_eq (hr : 0 < R) (M : ℝ) : 10^8*(R*threshold R M) = M := by
  unfold threshold
  field_simp

theorem dyad_cover (hk : 0 < K) (m : ℕ) (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ f j)
    (h : ∀ j ≤ m, dyad K j ≤ x → min x (dyad K m) ≤ 2*dyad K j → f j = 1) :
    cap K (dyad K m) x ^ 2 ≤ 4 * ∑ j ∈ range (m+1), dyad K j ^ 2 * f j := by
  have hp' (j) (_ : j ∈ range (m+1)) := mul_nonneg (sq_nonneg (dyad K j)) (hp j)
  have hb := hk.le.trans (dyad_lower hk.le m)
  rcases le_or_gt x K with hh|hh
  · rw [cap_zero hb hh,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (sum_nonneg hp')
  obtain ⟨j,hj,h1,h2⟩ := pick_scale hk m hh
  have ht := single_le_sum hp' (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [h j hj h1 h2,mul_one] at ht
  obtain ⟨h3,h4⟩ := cap_bounds hk.le hb hx
  linarith only [ht,pow_le_pow_left₀ h3 (h4.trans h2) 2]

theorem miss_cover (hr : 0 < R) (hk : 0 < K) (m : ℕ) (x : State n)
    :
    missed K (dyad K m) (vol 0 R x) (vol (site 0 R) R x) ≤
      4 * ∑ j ∈ range (m+1), dyad K j^2*isolated R (threshold R (dyad K j)) eps x := by
  have hp (j) : 0 ≤ isolated R (threshold R (dyad K j)) eps x :=
    (isolated_test _ _ _).pos _
  unfold missed
  split
  next h =>
    refine dyad_cover hk m ((down_pos _ _ _).trans (down_vol _ _ _)) _ hp ?_
    intro j _ h1 h2
    rw [isolated,threshold_eq hr]
    apply ite_eq_left
    refine ⟨h1,?_⟩
    have ht := threshold_eq hr (dyad K j)
    unfold bonus at h
    unfold eps
    linarith only [ht,h,h2,dyad_lower hk.le j,hk]
  exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j))

theorem dyad_squares (K : ℝ) (m : ℕ) :
    ∑ j ∈ range (m+1), dyad K j^2 ≤ 2*dyad K m^2 := by
  induction m with
  | zero => rw [Nat.zero_add,sum_range_one]; linarith only [sq_nonneg (dyad K 0)]
  | succ m ih =>
    rw [sum_range_succ,dyad_succ]
    linarith only [ih,sq_nonneg (dyad K m)]

end
end RingGap.Fit
