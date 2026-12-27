import Smooth

namespace RingGap
noncomputable section
open Finset
open Real
variable {n : ℕ} [NeZero n]

def powerSum (p : ℕ) (z : Vec n) := ∑ i, pad p (z i)^p
def smooth (p : ℕ) (z : Vec n) := exp (log (powerSum p z) / p)

variable {p : ℕ}

theorem choose_power (n : ℕ) [NeZero n] :
    ∃ p : ℕ, 0 < p ∧ (n:ℝ) ≤ 3^p ∧ (p:ℝ) ≤ 2*logN n := by
  have hl := logN_one n
  let q := ⌈logN n⌉₊
  have hq : logN n ≤ q := Nat.le_ceil _
  have hq' : (q:ℝ) < logN n + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1 : 1 ≤ (q:ℝ) := hl.trans hq
  refine ⟨q,by exact_mod_cast h1,?_,by linarith⟩
  have he : exp 1 ≤ 3 := by
    linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le (show |(1:ℝ)| ≤ 1 by norm_num))).2]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he q)
  have hn := NeZero.pos n
  rw [← exp_nat_mul,mul_one,← log_le_iff_le_exp (by positivity)]
  unfold logN at hq
  linarith

omit [NeZero n] in
theorem smooth_pos (p : ℕ) (z : Vec n) : 0 < smooth p z :=
  exp_pos _

theorem smooth_pow (hp : 0 < p) (z : Vec n) : smooth p z ^ p = powerSum p z := by
  have hh : 0 < powerSum p z :=
    sum_pos (fun i _ => pow_pos (pad_pos hp _) _) univ_nonempty
  rw [smooth,← exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log hh]

theorem smooth_dominates (hp : 0 < p) (z : Vec n) (i : Fin n) : z i ^ 2 ≤ smooth p z := by
  have h : pad p (z i) ^ p ≤ smooth p z ^ p := by
    rw [smooth_pow hp]
    exact single_le_sum (f := fun j => pad p (z j)^p)
      (fun _ _ => pow_nonneg (pad_pos hp _).le _) (mem_univ i)
  have he : z i ^ 2 ≤ pad p (z i) := le_add_of_nonneg_right (by positivity)
  exact he.trans (le_of_pow_le_pow_left₀ hp.ne' (smooth_pos p z).le h)

theorem smooth_zero (hp : 0 < p) (hn : (n:ℝ) ≤ 3^p) :
    smooth p (0 : Vec n) ≤ 12*(p:ℝ)^2 := by
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity) (n := p)
  rw [smooth_pow hp,show 12*(p:ℝ)^2 = 3*(4*(p:ℝ)^2) by ring,mul_pow]
  simp only [powerSum,Pi.zero_apply,pad,zero_pow (by decide : 2 ≠ 0),zero_add,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem power_weight {w y : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hy : 0 ≤ y) :
    w^(p-1)*y ≤ 3*w^p + 3*(y/3)^p := by
  have h1 : w^(p-1)*w = w^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have h2 : (y/3)^(p-1)*(y/3) = (y/3)^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rcases le_total (y/3) w with h|h
  · linarith only [h1,mul_le_mul_of_nonneg_left h (pow_nonneg hw (p-1)),
      show 0 ≤ (y/3)^p by positivity]
  · linarith only [h2,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw h (p-1)) hy,
      pow_nonneg hw p]

theorem smooth_weights (hp : 0 < p) (hn : (n:ℝ) ≤ 3^p) (z : Vec n) :
    ∑ i, (pad p (z i))^(p-1) ≤ 6 * smooth p z ^ (p-1) := by
  have hy := smooth_pos p z
  have hh := sum_le_sum (s := univ) fun i _ => power_weight hp (pad_pos hp (z i)).le hy.le
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← show smooth p z ^ p = ∑ i, pad p (z i) ^ p from smooth_pow hp z] at hh
  have he : (3:ℝ)^p * (3 * (smooth p z / 3)^p) = 3*smooth p z ^ p := by
    rw [mul_left_comm,← mul_pow]; congr 2; ring
  apply le_of_mul_le_mul_right _ hy
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hp]
  linarith only [hh,he,mul_le_mul_of_nonneg_right hn
    (show 0 ≤ 3*(smooth p z/3)^p by positivity)]

end
end RingGap
