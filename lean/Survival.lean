import Stopping

namespace RingGap
noncomputable section
variable {n : ℕ} [NeZero n]

def survive (i : Mark n) : ℕ → State n → ℝ
  | 0, _ => 1
  | m+1, x => if hit around (pick x) i then 0 else jobs n fun a => survive i m (update x a)

theorem survive_unit (i : Mark n) (m : ℕ) (x : State n) :
    0 ≤ survive i m x ∧ survive i m x ≤ 1 := by
  induction m generalizing x with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ m ih =>
    rw [survive]
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨Avg.ge _ fun _ => (ih _).1,Avg.le _ fun _ => (ih _).2⟩

def stopped (R d : ℝ) := if d < R then d*(6*R-d) else R^2

theorem stopped_pos {R d : ℝ} (hd : 0 ≤ d) : 0 ≤ stopped R d := by
  unfold stopped
  split
  · exact mul_nonneg hd (by linarith)
  · exact sq_nonneg _

theorem stopped_hi {R d : ℝ} (hr : 1 ≤ R) (hd : d ≤ R+2) :
    stopped R d ≤ d*(6*R-d) := by
  unfold stopped
  split
  · exact le_rfl
  · exact (show R^2 ≤ d*R by nlinarith).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

theorem stopped_step (hn : 3 ≤ n) (x : State n) (i : Mark n) (hh : ¬hit around (pick x) i)
    {R : ℝ} (hr : 1 ≤ R) (hd : barrier i x < R) :
    jobs n (fun a => stopped R (barrier i (update x a))) ≤ stopped R (barrier i x) - 1/n := by
  let d := barrier i x
  have h := barrier_loss hn x i hh (r := 6*R-2*d) (by unfold d; linarith)
  have point (a : Mark n) : stopped R (barrier i (update x a)) ≤ stopped R d +
      quadLoss (6*R-2*d) (barrier i (update x a) - d) := by
    apply le_trans (stopped_hi hr ((barrier_rise x i a).trans (by linarith)))
    rw [stopped,ite_eq_left hd,quadLoss]
    change _ ≤ _ + ((6*R-2*barrier i x)*_ - _)
    dsimp [d]
    exact le_of_eq (by ring)
  have h' := (jobs n).mono point
  rw [Avg.add,Avg.const] at h'
  dsimp only [d] at *
  rw [neg_div] at h
  linarith only [h',h]

theorem stop_count (hn : 3 ≤ n) (i : Mark n) (m : ℕ) (x : State n)
    {R : ℝ} (hr : 1 ≤ R) (hm : (m:ℝ) ≤ n*R^2) :
    R^2*survive i m x ≤ stopped R (barrier i x) + (R^2-(m:ℝ)/n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  induction m generalizing x with
  | zero =>
    simp only [survive,mul_one,Nat.cast_zero,zero_div,sub_zero]
    linarith [stopped_pos (R := R) (barrier_pos i x)]
  | succ m ih =>
    have h : 0 ≤ R^2-((m+1:ℕ):ℝ)/n := sub_nonneg.mpr
      ((div_le_iff₀ hp).mpr (by linarith))
    by_cases hd : barrier i x < R
    · rw [survive]
      split
      · rw [mul_zero]
        exact add_nonneg (stopped_pos (barrier_pos i x)) h
      next hh =>
        have hm' : (m:ℝ) ≤ n*R^2 := by rw [Nat.cast_succ] at hm; linarith
        have hh' := (jobs n).mono fun a => ih (update x a) hm'
        rw [Avg.scale,Avg.add,Avg.const] at hh'
        rw [Nat.cast_succ,add_div]
        linarith only [hh',stopped_step hn x i hh hr hd]
    · rw [stopped,ite_eq_right hd]
      exact (mul_le_of_le_one_right (sq_nonneg R) (survive_unit i _ x).2).trans
        (le_add_of_nonneg_right h)

theorem survive_bound (hn : 3 ≤ n) (i : Mark n) (m : ℕ) (x : State n)
    {R : ℝ} (hr : 1 ≤ R) (hm : (m:ℝ) = n*R^2) :
    R*survive i m x ≤ 6*barrier i x := by
  have hp := NeZero.pos n
  have h := stop_count hn i m x hr hm.le
  rw [hm,mul_div_cancel_left₀ _ (by positivity),sub_self,add_zero] at h
  by_cases hd : barrier i x < R
  · rw [stopped,ite_eq_left hd] at h
    apply le_of_mul_le_mul_left _ (show 0 < R by linarith)
    linarith only [h,sq_nonneg (barrier i x)]
  · linarith [mul_le_of_le_one_right (show 0 ≤ R by linarith) (survive_unit i m x).2]

end
end RingGap
