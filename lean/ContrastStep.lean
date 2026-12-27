import ColumnBudget

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n r p : ℕ} [NeZero n] [NeZero r]

def mix (w z : Vec n) := ∑ i, w i*z i

def bump (w : Vec n) (k : ℕ) (x : State n) (a : Mark n) :=
  mix w (fun v => jump k x v a)

structure Allowed (B : ℕ → State n → ℝ) (w : Vec n) : Prop where
  unit : ∑ i, |w i| ≤ 1
  square : ∀ k x, jobs n (fun a => bump w k x a ^ 2) ≤ B k x

variable {w : Vec n} {B : ℕ → State n → ℝ}

theorem bump_mean (w : Vec n) (k : ℕ) (x : State n) :
    jobs n (bump w k x) = 0 := by
  unfold bump mix
  simp only [Avg.sum,Avg.scale,jump_mean,mul_zero,sum_const_zero]

theorem Allowed.small (h : Allowed B w) (k : ℕ) (x : State n) (a : Mark n) :
    |bump w k x a| ≤ 1 := by
  unfold bump mix
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) h.unit)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (jump_abs _ _ _ _)

def advance (W : Fin r → Vec n) (k : ℕ) (x : State n) (z : Vec r) (a : Mark n) : Vec r :=
  fun i => z i + bump (W i) k x a

variable {W : Fin r → Vec n}

omit [NeZero r] in
theorem coordinate (hp : 0 < p) (h : ∀ i, Allowed B (W i))
    (k : ℕ) (x : State n) (z : Vec r) (i : Fin r) :
    jobs n (fun a => pad p (advance W k x z a i)^p) ≤
      pad p (z i)^p + (pad p (z i)^(p-1)*(9*(p:ℝ)^2))*B k x := by
  have hu := (jobs n).mono fun a =>
    power_change hp (z i) (bump (W i) k x a) ((h i).small k x a)
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,bump_mean,mul_zero,add_zero,Avg.scale] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((h i).square k x)
    (mul_nonneg (pow_nonneg (pad_pos hp _).le _) (by positivity))))

theorem increment (hp : 0 < p) (hc : (r:ℝ) ≤ 3^p) (h : ∀ i, Allowed B (W i))
    (k : ℕ) (x : State n) (z : Vec r) :
    jobs n (fun a => smooth p (advance W k x z a)) ≤ smooth p z + 54*p*B k x := by
  have hy := smooth_pos p z
  have hb : 0 ≤ B k x :=
    le_trans ((jobs n).ge fun a => sq_nonneg (bump (W 0) k x a)) ((h 0).square k x)
  have hu := (jobs n).mono fun a =>
    tangent_scaled hp hy (smooth_pos p (advance W k x z a)).le
  simp only [smooth_pow hp,Avg.add,Avg.scale,Avg.sub,Avg.const] at hu
  unfold powerSum at hu
  rw [Avg.sum] at hu
  have hh := sum_le_sum (s := univ) fun i _ => coordinate hp h k x z i
  rw [sum_add_distrib,← sum_mul,← sum_mul] at hh
  have hw := mul_le_mul_of_nonneg_right (smooth_weights hp hc z)
    (show 0 ≤ 9*(p:ℝ)^2 * B k x by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) * smooth p z ^ (p-1) by positivity)
  linarith only [hu,hh,hw]

end
end RingGap.Sharp
