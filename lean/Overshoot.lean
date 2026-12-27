import Oriented

/-! Upward motion of a large slope. Squaring just the upward excess lets
the cutoff depend on the initial slope without smoothing the hinge. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def plus (K g : ℝ) := max (g-K) 0

theorem plus_pos (K g : ℝ) : 0 ≤ plus K g := le_max_right _ _

theorem plus_step (K g h : ℝ) :
    plus K h ^ 2 ≤ plus K g ^ 2 + 2 * plus K g * (h-g) + (h-g)^2 := by
  unfold plus
  rcases le_total h K with hh|hh
  · rw [max_eq_right (sub_nonpos.mpr hh)]
    linarith only [sq_nonneg (max (g-K) 0 + (h-g))]
  rw [max_eq_left (sub_nonneg.mpr hh)]
  rcases le_total g K with hg|hg
  · rw [max_eq_right (sub_nonpos.mpr hg)]
    linarith only [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 2*h-K-g by linarith)]
  rw [max_eq_left (sub_nonneg.mpr hg)]
  exact le_of_eq (by ring)

theorem rise_eq (K g h : ℝ) :
    max (plus K h - plus K g) 0 = plus (max K g) h := by
  unfold plus
  simp only [max_def]
  split_ifs <;> linarith

theorem rising (hn : 3 ≤ n) (i : Mark n) (x : State n) {K : ℝ} (hk : 1 ≤ K) :
    jobs n (fun a => plus K (tilt i (update x a)) ^ 2) ≤ plus K (tilt i x)^2 + 4/n := by
  have hh := (jobs n).mono fun a => plus_step K (tilt i x) (tilt i (update x a))
  rw [Avg.add,Avg.add,Avg.const,Avg.scale] at hh
  have h : 2*plus K (tilt i x)*jobs n (fun a => tilt i (update x a) - tilt i x) ≤ 0 := by
    rcases le_total (tilt i x) K with h|h
    · rw [plus,max_eq_right (sub_nonpos.mpr h),mul_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (plus_pos _ _))
      (tilt_drift hn i x (by linarith))
  linarith only [h,hh,tilt_noise hn i x]

theorem rare_rise (hn : 3 ≤ n) (i : Mark n) (x : State n) {K L : ℝ}
    (hk : 2 ≤ K) (hl : K ≤ L) :
    jobs n (fun a => plus L (tilt i (update x a))^2) ≤
      plus L (tilt i x)^2 + 8/((n:ℝ)*K) * tail (K/2) (slope i.1 x) := by
  have hp := NeZero.pos n
  have hn' : 0 < (n:ℝ) := by positivity
  have hk' : 0 < K := by linarith
  by_cases h : K/2 < |slope i.1 x|
  · apply (rising hn i x (by linarith : 1 ≤ L)).trans
    apply add_le_add le_rfl
    rw [tail,ite_eq_left h,div_mul_eq_mul_div,div_le_div_iff₀ hn' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.le hn'.le]
  apply Avg.le
  intro a
  have hu := (abs_le.mp (tilt_change i a x)).2
  have hv : tilt i x ≤ K/2 := (le_abs_self _).trans ((tilt_abs i x).trans_le (le_of_not_gt h))
  rw [plus,max_eq_right (by linarith : tilt i (update x a) - L ≤ 0),tail,ite_eq_right h]
  linarith [sq_nonneg (plus L (tilt i x))]

theorem gain_price (K g h ε : ℝ) (hk : 2 ≤ K) (he : 0 < ε) :
    plus (max K g) h ≤ ε * tail (K/2) h + 1/(ε*K) * (plus (max K g) h)^2 := by
  have hp : 0 < K := by linarith
  by_cases ht : h ≤ max K g
  · rw [plus,max_eq_right (sub_nonpos.mpr ht),zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_nonneg he.le (tail_pos _ _)
  have hh : K ≤ |h| := (le_max_left K g).trans ((le_of_not_ge ht).trans (le_abs_self _))
  rw [tail,ite_eq_left (show K/2 < |h| by linarith),one_div,inv_mul_eq_div,
    ← sub_le_iff_le_add',le_div_iff₀ (mul_pos he hp)]
  linarith only [sq_nonneg (plus (max K g) h - ε*K),
    mul_nonneg (sq_nonneg ε) (mul_nonneg hp.le (sub_nonneg.mpr hh)),
    mul_nonneg (mul_pos he hp).le (plus_pos (max K g) h)]

theorem shortfall (K g h ε : ℝ) (hk : 2 ≤ K) (he : 0 < ε) :
    max (plus K g - plus K h) 0 ≤
      (plus K g - plus K h) + ε * tail (K/2) h +
      1/(ε*K) * (plus (max K g) h)^2 := by
  have h1 := gain_price K g h ε hk he
  have h2 := rise_eq K g h
  rw [max_def] at h2 ⊢
  split_ifs at h2 ⊢ <;> linarith

end
end RingGap
