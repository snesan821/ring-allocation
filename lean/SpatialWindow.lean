import PeakTail

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k M a R : ℕ} [NeZero n] {E : Avg (State n)} {C h : ℝ}

def resolution (a : ℕ) := (a+1+width a)*(2*a+2)

theorem scan_mean (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C)
    (hk : 0 < k) (hm : 2*k ≤ M) (hh : 1 ≤ h)
    (he : (n:ℝ)^3 ≤ k*h^(width a)) (hr : R ≤ 2*n) (hu : R*h^(resolution a) ≤ 8*n) :
    h^(a+1) * lists E (2*k) (windowSum k (osc R)) ≤ 250000*C*k := by
  let g := h^(a+1+width a)
  have hg : 1 ≤ g := one_le_pow₀ hh
  rw [resolution,pow_mul] at hu
  obtain ⟨T,ht⟩ := hs.localFee hc hk hm hg (Nat.cast_nonneg R) hu
  have h0 := lists_mono E (2*k) (scan_window hn hk hr (zero_lt_one.trans_le hg) T)
  simp only [div_eq_mul_inv,Avg.add,Avg.scale,Avg.right] at h0 ht
  have hp : 0 < h := by linarith
  have hC : 0 < C := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < h^(width a) by positivity)
  unfold g at h0 ht
  rw [pow_add h (a+1)] at h0 ht
  linarith only [h0,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (hs.mean hk hm) (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left he hC.le,show 0 ≤ C*(n:ℝ)^3 by positivity]

theorem spatial (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C)
    (hk : 0 < k) (hm : 2*k ≤ M) (hh : 1 ≤ h)
    (he : (n:ℝ)^3 ≤ k*h^(width a)) (hr : R ≤ 2*n) (hu : R*h^(resolution a) ≤ 8*n) :
    h * lists E (2*k) (windowSum k (modulus R)) ≤ 10^11*C^2*(n:ℝ)^2 := by
  obtain ⟨U,h0,hU,hf⟩ := hs.cut hk hm hh
  have hp := zero_lt_one.trans_le hh
  have hC := zero_lt_one.trans_le hc
  have ht (xs : List (State n)) (hx : xs.length = 2*k) :
      (k:ℝ)*windowSum k (modulus R) xs ≤
        40000*C*(n:ℝ)^2*h^a * windowSum k (osc R) xs + (2*k)*U xs := by
    have hv : windowSum k (osc R) xs ≤ 2*k := by
      simpa only [windowSum,sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ)] using
        sum_le_sum (s := range k) fun s _ =>
          (show osc R (xs.take (k+s)) ≤ (2:ℝ) from min_le_left _ _)
    linarith only [modulus_window hn hk R xs hx,
      mul_le_mul_of_nonneg_right (hf xs hx) (window_pos (osc_pos R) k xs),
      mul_le_mul_of_nonneg_right hv (h0 xs)]
  have hw := lists_mono E (2*k) ht
  rw [Avg.scale,Avg.add,Avg.scale,Avg.scale] at hw
  have hv := scan_mean hn hc hs hk hm hh he hr hu
  rw [pow_succ] at hv
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ C*(n:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [hc])
      (show 0 ≤ (n:ℝ)^2*k by positivity),
    show 0 ≤ C^2*(n:ℝ)^2*k by positivity]

end
end RingGap.Sharp
