import FitCut

namespace RingGap.Fit
noncomputable section
open Finset Real RingGap.Small
variable {n : ℕ} [NeZero n] {E : Finset (Fin n)} {a B : ℝ} {x : State n}

theorem cut_unit (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (hb : 2 ≤ B) (x : State n) :
    0 ≤ cut hn E ha B x ∧ cut hn E ha B x ≤ band hn E ha B x ∧ band hn E ha B x ≤ 1 := by
  refine ⟨le_min (div_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one,?_⟩
  unfold band
  split
  · exact ⟨min_le_right _ _,le_rfl⟩
  next h =>
    simp [cut,raw,plus,show radius hn E ha x-B ≤ 0 by linarith]

theorem cut_full (hn : 3 ≤ n) (ha : 0 < a) (hb : 2 ≤ B)
    (h : 2*B ≤ radius hn E ha x) : cut hn E ha B x = 1 := by
  have ht : B ≤ plus B (radius hn E ha x) := le_trans (by linarith) (le_max_left _ _)
  have hp : 0 < B := by linarith
  exact min_eq_right ((one_le_div (by positivity : 0 < B^2)).mpr
    (pow_le_pow_left₀ hp.le ht 2))

theorem cut_slope (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (hb : 2 ≤ B)
    (x : State n) (v : Fin n) :
    |cut hn E ha B (addJob x v) - cut hn E ha B x| ≤ (2/B)*band hn E ha B x := by
  have hp : 0 < B := by linarith
  have hm := abs_le.mp (radius_move hn E ha x v)
  let g := fun y => min (plus B (radius hn E ha y)) B
  have pos (y) : 0 ≤ g y := le_min (plus_pos _ _) hp.le
  have cap (y) : g y ≤ B := min_le_right _ _
  have eq (y) : cut hn E ha B y = g y ^ 2 / B^2 := by
    unfold cut raw g
    rcases le_total (plus B (radius hn E ha y)) B with h|h
    · rw [min_eq_left h,min_eq_left ((div_le_one (by positivity : 0 < B^2)).mpr
        (pow_le_pow_left₀ (plus_pos _ _) h 2))]
    rw [min_eq_right h,min_eq_right ((one_le_div (by positivity : 0 < B^2)).mpr
      (pow_le_pow_left₀ hp.le h 2)),div_self (by positivity)]
  rw [eq,eq,← sub_div,abs_div,abs_of_nonneg (sq_nonneg B),band]
  split
  · have hg : |g (addJob x v) - g x| ≤ 1 := by
      unfold g plus
      rw [abs_le]
      simp only [max_def,min_def]
      split_ifs <;> constructor <;> linarith
    rw [mul_one,div_le_div_iff₀ (by positivity) hp,sq_sub_sq,abs_mul]
    have hsum : |g (addJob x v) + g x| ≤ 2*B := by
      rw [abs_of_nonneg (add_nonneg (pos _) (pos _))]
      linarith only [cap (addJob x v),cap x]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul hsum hg (abs_nonneg _) (by positivity)) hp.le]
  next h =>
    have h1 : radius hn E ha x - B ≤ 0 := by linarith
    have h2 : radius hn E ha (addJob x v) - B ≤ 0 := by linarith
    simp [g,plus,h1,h2]

theorem cut_drift (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (hb : 2 ≤ B)
    (x : State n) :
    gen (cut hn E ha B) x ≤ (4*(touches E).card/B^2)*band hn E ha B x := by
  obtain ⟨w,hw⟩ := exists_certificate hn E ha x
  have hp : 0 < B := by linarith
  have hl := (weight_bounds hp (show 0 ≤ radius hn E ha x from sqrt_nonneg _)).1
  have h := raw_drift hn ha hb hw
  have hu : gen (raw hn E ha B) x ≤ (4*(touches E).card)*band hn E ha B x :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl ha.le) (active_pos _ _))) h
  rw [gen] at hu ⊢
  rcases min_choice (raw hn E ha B x / B^2) (1:ℝ) with he|he
  · have ht : P (cut hn E ha B) x ≤ P (raw hn E ha B) x / B^2 := by
      rw [P_eq,P_eq,div_eq_mul_inv,← Avg.right]
      exact Avg.mono _ fun _ => (min_le_left _ _).trans_eq (div_eq_mul_inv _ _)
    rw [show cut hn E ha B x = _ from he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht
    field_simp
    linarith only [hu,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
  · have ht : P (cut hn E ha B) x ≤ 1 := by
      rw [P_eq]; exact Avg.le _ fun _ => min_le_right _ _
    rw [show cut hn E ha B x = 1 from he]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr ht)).trans
      (mul_nonneg (by positivity) (band_pos _ _ _ _ _))

end
end RingGap.Fit
