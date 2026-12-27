import PowerNorm

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {p : ℕ}

theorem tangent_scaled {y u : ℝ} (hp : 0 < p) (hy : 0 < y) (hu : 0 ≤ u) :
    y^p + (p:ℝ)*y^(p-1)*(u-y) ≤ u^p := by
  have hh := mul_le_mul_of_nonneg_left (tangent_pow (u/y) (by positivity) p)
    (pow_nonneg hy.le p)
  rw [div_pow,mul_div_cancel₀ _ (by positivity)] at hh
  refine le_trans (le_of_eq ?_) hh
  conv_rhs => rw [show y^p = y^(p-1)*y by rw [← pow_succ,Nat.sub_add_cancel hp]]
  rw [show y^p = y^(p-1)*y by rw [← pow_succ,Nat.sub_add_cancel hp]]
  field_simp

def jumped (k : ℕ) (x : State n) (z : Vec n) (a : Mark n) : Vec n :=
  fun i => z i + jump k x i a

theorem coordinate_step (hn : 3 ≤ n) (hp : 0 < p) (k : ℕ) (x : State n) (z : Vec n) (i : Fin n) :
    jobs n (fun a => pad p (jumped k x z a i)^p) ≤
      pad p (z i)^p + (pad p (z i)^(p-1)*(9*(p:ℝ)^2))*budget k x := by
  have h := (jobs n).mono fun a => power_change hp (z i) (jump k x i a) (jump_abs k x i a)
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,jump_mean,mul_zero,add_zero,Avg.scale] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (common hn k x i)
    (mul_nonneg (pow_nonneg (pad_pos hp _).le _) (by positivity))))

theorem smooth_increment (hn : 3 ≤ n) (hp : 0 < p) (hc : (n:ℝ) ≤ 3^p)
    (k : ℕ) (x : State n) (z : Vec n) :
    jobs n (fun a => smooth p (jumped k x z a)) ≤ smooth p z + 54*p*budget k x := by
  have hy := smooth_pos p z
  have hb : 0 ≤ budget k x :=
    le_trans ((jobs n).ge fun a => sq_nonneg (jump k x 0 a)) (common hn k x 0)
  have hu := (jobs n).mono fun a =>
    tangent_scaled hp hy (smooth_pos p (jumped k x z a)).le
  simp only [smooth_pow hp,Avg.add,Avg.scale,Avg.sub,Avg.const] at hu
  unfold powerSum at hu
  rw [Avg.sum] at hu
  have hh := sum_le_sum (s := univ) fun i _ => coordinate_step hn hp k x z i
  rw [sum_add_distrib,← sum_mul,← sum_mul] at hh
  have hw := mul_le_mul_of_nonneg_right (smooth_weights hp hc z)
    (show 0 ≤ 9*(p:ℝ)^2 * budget k x by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) * smooth p z ^ (p-1) by positivity)
  linarith only [hu,hh,hw]

end
end RingGap
