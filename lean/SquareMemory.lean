import PairFourth

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]
set_option exponentiation.threshold 257

theorem ordinary_radius {p : PairState n} (hw : wide p)
    (h : variation p.1 ≤ (n:ℝ)^6) : radial p ≤ 3*(n:ℝ)^12 := by
  refine (radial_variation hw h).trans ?_
  rw [show ((n:ℝ)^6)^2 = (n:ℝ)^12 by ring]
  linarith only [show 1 ≤ (n:ℝ)^12 from one_le_pow₀ (by exact_mod_cast NeZero.pos n)]

theorem rare_large (hn : 3 ≤ n) (p : PairState n) (hw : wide p) :
    (n:ℝ)^5 ≤ (1/(n:ℝ))*variation p.1 + 3^257*((n:ℝ)^3090*drain p) := by
  have hv : 0 ≤ variation p.1 := sum_nonneg fun _ _ => abs_nonneg _
  have hd := drain_pos hn p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  by_cases h : variation p.1 ≤ (n:ℝ)^6
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hp := radius_one p
    have ht := (drain_wide hn hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (ordinary_radius hw h) 257) hn'.le) hd)
    have hu := mul_le_mul_of_nonneg_left ht (pow_nonneg hn'.le 5)
    rw [mul_one,mul_pow,← pow_mul] at hu
    refine hu.trans_eq ?_
    rw [show (3090:ℕ) = 5 + (1 + 12*257) from rfl,pow_add (n:ℝ) 5,
      pow_add (n:ℝ) 1,pow_one]
    ring
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg hn'.le 3090) hd))
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hn',← pow_succ]
    exact le_of_not_ge h

theorem square_cutoff (hn : 3 ≤ n) (p : PairState n) :
    gap2 (deltaW p) ≤ 9 + (1/(n:ℝ))*variation p.1 + 3^257*((n:ℝ)^3090*drain p)
      + (1/(n:ℝ)^5)*gap2 (deltaW p)^2 := by
  have hv : 0 ≤ variation p.1 := sum_nonneg fun _ _ => abs_nonneg _
  have hd := drain_pos hn p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hs : 0 ≤ (1/(n:ℝ)^5)*gap2 (deltaW p)^2 := by positivity
  by_cases h : 3 ≤ gap (deltaW p)
  · have hh := rare_large hn p (wide_of_gap h)
    have he : gap2 (deltaW p) ≤ (n:ℝ)^5 + (1/(n:ℝ)^5)*gap2 (deltaW p)^2 := by
      field_simp
      nlinarith only [sq_nonneg ((n:ℝ)^5 - gap2 (deltaW p)),sq_nonneg ((n:ℝ)^5),
        sq_nonneg (gap2 (deltaW p))]
    linarith only [hh,he]
  · have ht : gap2 (deltaW p) ≤ 9 := by
      exact (pow_le_pow_left₀ (gap_nonneg _) (le_of_not_ge h) 2).trans (by norm_num)
    exact ht.trans (le_trans (le_add_of_nonneg_right (by positivity)) (le_trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg hn'.le 3090) hd))) (le_add_of_nonneg_right hs)))

theorem square_memory (hn : 3 ≤ n) {H : ℕ} [NeZero H] (h : n^3100 ≤ H) :
    ∃ m < n^3100, start H n (fun x => meanRange m x ^ 2) ≤ 10^130 * (n:ℝ) := by
  obtain ⟨m,hm,hd⟩ := good_count (n := n) H (d := 3090) (by decide)
  refine ⟨m,hm,(tandem_mean_square H m).trans ?_⟩
  have hk := hm.le.trans h
  have ht := (tandem (start H n) m).mono (square_cutoff hn)
  simp only [Avg.add,Avg.const,Avg.scale,tandem_left] at ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h1 := mul_le_mul_of_nonneg_left (shifted_variation (n := n) hk)
    (show 0 ≤ 1/(n:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (tandem_fourth (n := n) hk)
    (show 0 ≤ 1/(n:ℝ)^5 by positivity)
  rw [show 1/(n:ℝ)*(2*n) = 2 by field_simp] at h1
  rw [show 1/(n:ℝ)^5*(10^12*n^6) = 10^12*n by field_simp] at h2
  norm_num only [show (3:ℝ)^257 = 3*3^256 by ring] at ht
  linarith only [h1,h2,ht,hd,show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n]

end
end RingGap
