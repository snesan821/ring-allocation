import Mirror

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def rise (K : ℝ) (i : Mark n) (x y : State n) :=
  (plus (max K (tilt i x)) (tilt i y))^2

def chargeTail (K : ℝ) (i : Mark n) (y : State n) := tail (K/2) (slope i.1 y)

theorem rise_step (hn : 3 ≤ n) (i : Mark n) (x y : State n) {K : ℝ} (hk : 2 ≤ K) :
    slow 1 y (rise K i x) ≤ rise K i x y + 8/((n:ℝ)*K)*chargeTail K i y := by
  change (rise K i x y + jobs n (fun a => rise K i x (update y a)))/2 ≤ _
  have h := rare_rise hn i y hk (le_max_left K (tilt i x))
  have ht : 0 ≤ 8/((n:ℝ)*K)*chargeTail K i y := by
    have hp : 0 < K := by linarith
    exact mul_nonneg (by positivity) (tail_pos _ _)
  unfold rise chargeTail at *
  linarith only [h,ht]

theorem rise_time (hn : 3 ≤ n) (i : Mark n) (x : State n) {K : ℝ} (hk : 2 ≤ K) (j : ℕ) :
    slow j x (rise K i x) ≤
      8/((n:ℝ)*K)*∑ l ∈ range j, slow l x (chargeTail K i) := by
  induction j with
  | zero =>
    change rise K i x x ≤ _
    simp [rise,plus,sub_nonpos.mpr (le_max_right K (tilt i x))]
  | succ j ih =>
    have h := (slow j x).mono (fun y => rise_step hn i x y hk)
    rw [Avg.add,Avg.scale,← slow_last] at h
    rw [sum_range_succ,mul_add]
    exact h.trans (add_le_add ih le_rfl)

theorem rise_avg (hn : 3 ≤ n) (i : Mark n) (E : Avg (State n)) {K : ℝ} (hk : 2 ≤ K) (j : ℕ) :
    E (fun x => slow j x (rise K i x)) ≤
      8/((n:ℝ)*K)*∑ l ∈ range j, later E l (chargeTail K i) := by
  have h := E.mono fun x => rise_time hn i x hk j
  rw [Avg.scale,Avg.sum] at h
  exact h

def excess (K : ℝ) (i : Mark n) (x : State n) := plus K (tilt i x)

theorem win_loss (hn : 3 ≤ n) (i : Mark n) (x y : State n) {K : ℝ} (hk : 2 ≤ K) :
    excess K i x * wins i y ≤ loss i (x,y) := by
  unfold excess plus wins
  by_cases hx : tilt i x ≤ K
  · rw [max_eq_right (sub_nonpos.mpr hx),zero_mul]; exact loss_pos _ _
  rw [max_eq_left (by linarith : 0 ≤ tilt i x - K)]
  split
  next hy =>
    have hne : pick x i ≠ pick y i := by
      rw [tilted_pick,tilted_pick,ite_eq_left hy,ite_eq_right (show ¬tilt i x ≤ 0 by linarith)]
      exact (ends_ne hn i).symm
    simp only [loss,hne,↓reduceIte]
    linarith only [le_abs_self (tilt i x - tilt i y),hy,hk,show 0 ≤ (1:ℝ)/n by positivity]
  next => rw [mul_zero]; exact loss_pos _ _

end
end RingGap
