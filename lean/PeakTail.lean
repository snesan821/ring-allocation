import PeakWindow

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k M a : ℕ} [NeZero n] {E : Avg (State n)} {C h : ℝ}

theorem late_window (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C)
    (hm : 2*k ≤ M) (hh : 1 ≤ h) (he : (n:ℝ)^3*h^(width a) ≤ k) :
    h * lists E (2*k) (windowSum k peak) ≤ 10^11*C^2*(n:ℝ)^2 := by
  have hp := zero_lt_one.trans_le hh
  have hC := zero_lt_one.trans_le hc
  have hb : (n:ℝ)^3 ≤ k :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)).trans he
  have hk : 2 ≤ k := by
    have hh' : n^3 ≤ k := by exact_mod_cast hb
    exact le_trans (by omega : 2 ≤ n) ((Nat.le_self_pow (by decide : 3 ≠ 0) n).trans hh')
  have hk' : 0 < k := by omega
  obtain ⟨U,hu,hU,hf⟩ := hs.cut hk' hm hh
  have ht (xs : List (State n)) (hx : xs.length = 2*k) :
      h*windowSum k peak xs ≤ 12800000000*C^2*(n:ℝ)^2 + (2*h)*U xs := by
    rcases le_or_gt (fuel k xs) (80000*C*(n:ℝ)^2*h^a) with hl|hl
    · refine le_add_of_le_of_nonneg (sum_window hk' xs ?_)
        (mul_nonneg (by positivity) (hu xs))
      intro s h1 h2
      have hw := late hn hk h1 (show s ≤ xs.length by omega)
      have hq := mul_le_mul_of_nonneg_left (hw.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fuel_pos _ _) hl 2)
          (by positivity))) hp.le
      have hf' : (n:ℝ)^3*(h^a)^2*h ≤ k := by
        have h3 : 2*a+1 ≤ width a := by unfold width; omega
        have ht' := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh h3)
          (show 0 ≤ (n:ℝ)^3 by positivity)).trans he
        rw [pow_succ h,mul_comm 2 a,pow_mul] at ht'
        linarith only [ht']
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) by positivity)
      linarith only [hq,mul_le_mul_of_nonneg_left hf'
        (show 0 ≤ C^2*(n:ℝ)^2 by positivity)]
    have hw : windowSum k peak xs ≤ 2*U xs := by
      linarith only [peak_window hn hk' xs hx,hf xs hx,hl]
    linarith only [mul_le_mul_of_nonneg_left hw hp.le,
      show 0 ≤ C^2*(n:ℝ)^2 by positivity]
  have ht' := lists_mono E (2*k) ht
  rw [Avg.scale,Avg.add,Avg.const,Avg.scale] at ht'
  linarith only [ht',hU,mul_le_mul_of_nonneg_right
    (show C ≤ C^2 by nlinarith only [hc]) (sq_nonneg (n:ℝ)),
    show 0 ≤ C^2*(n:ℝ)^2 by positivity]

end
end RingGap.Sharp
