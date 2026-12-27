import Cesaro

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def rate (x : State n) (i : Fin n) : ℝ := (cell (pick x) i).card
def pref (x y : ℤ) : ℝ := if x < y then 2 else if x = y then 1 else 0

theorem next_ne (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i :=
  fun h => prev_ne hn i (eq_sub_of_add_eq h).symm

theorem rate_eq (hn : 3 ≤ n) (x : State n) (i : Fin n) :
    rate x i = pref (x i) (x (i-1)) + pref (x i) (x (i+1)) := by
  have h := slots hn x i (fun _ => 1)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  rw [rate,h]
  simp [pick,prev_ne hn i,next_ne hn i,pref]
  split_ifs <;> first | norm_num1; done | omega

theorem rate_pos (x : State n) (i : Fin n) : 0 ≤ rate x i := Nat.cast_nonneg _

theorem rate_sum (x : State n) (g : Fin n → ℝ) :
    (∑ a, g (pick x a)) = ∑ i, rate x i * g i := by
  rw [← fiber_sum (pick x)]
  refine sum_congr rfl fun i _ => ?_
  have h : ∑ j ∈ cell (pick x) i, g (pick x j) = ∑ _j ∈ cell (pick x) i, g i :=
    sum_congr rfl fun j hj => by rw [(mem_cell _).mp hj]
  rw [h,sum_const,nsmul_eq_mul,rate]

theorem jobs_rate (x : State n) (g : Fin n → ℝ) :
    jobs n (fun a => g (pick x a)) * (2*n) = ∑ i, rate x i * g i := by
  have hp := NeZero.pos n
  rw [jobs_sum,rate_sum,div_mul_cancel₀ _ (by positivity)]

theorem pref_limits (x y : ℤ) : 0 ≤ pref x y ∧ pref x y ≤ 2 := by
  unfold pref
  split_ifs <;> norm_num

theorem down_rates (hn : 3 ≤ n) (x : State n) (i : Fin n) (hi : x (i+1) < x i) :
    rate x i ≤ 2 ∧ 2 ≤ rate x (i+1) := by
  rw [rate_eq hn,rate_eq hn,add_sub_cancel_right]
  have h0 : pref (x i) (x (i+1)) = 0 := by simp [pref,hi.ne',not_lt.mpr hi.le]
  have h1 : pref (x (i+1)) (x i) = 2 := by simp [pref,hi]
  rw [h0,h1,add_zero]
  exact ⟨(pref_limits _ _).2,le_add_of_nonneg_right (pref_limits _ _).1⟩

theorem up_rates (hn : 3 ≤ n) (x : State n) (i : Fin n) (hi : x i < x (i+1)) :
    2 ≤ rate x i ∧ rate x (i+1) ≤ 2 := by
  rw [rate_eq hn,rate_eq hn,add_sub_cancel_right]
  have h0 : pref (x (i+1)) (x i) = 0 := by simp [pref,hi.ne',not_lt.mpr hi.le]
  have h1 : pref (x i) (x (i+1)) = 2 := by simp [pref,hi]
  rw [h0,h1,zero_add]
  exact ⟨le_add_of_nonneg_left (pref_limits _ _).1,(pref_limits _ _).2⟩

def votes (x : State n) (v : Fin n) (i : Mark n) : ℝ := if pick x i = v then 1 else 0

theorem votes_sum (x : State n) (v : Fin n) : ∑ a, votes x v a = rate x v := by
  unfold votes rate cell
  rw [sum_boole]

end
end RingGap
