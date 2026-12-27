import Waiting

/-! Both orientations of a slope. The first vertex is the one favoured
by this mark on a tie. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def headV (i : Mark n) := if i.2 then i.1+1 else i.1
def footV (i : Mark n) := if i.2 then i.1 else i.1+1
def tilt (i : Mark n) (x : State n) := load (headV i) x - load (footV i) x

theorem ends_ne (hn : 3 ≤ n) (i : Mark n) : headV i ≠ footV i := by
  obtain ⟨i,_|_⟩ := i
  · exact (next_ne hn i).symm
  · exact next_ne hn i

theorem tilted_pick (i : Mark n) (x : State n) :
    pick x i = if tilt i x ≤ 0 then headV i else footV i := by
  obtain ⟨i,_|_⟩ := i <;>
    simp [tilt,headV,footV,pick,load] <;> split_ifs <;> first | rfl | omega

theorem tilted_rates (hn : 3 ≤ n) (i : Mark n) (x : State n) (h : 0 < tilt i x) :
    rate x (headV i) ≤ rate x (footV i) := by
  obtain ⟨i,_|_⟩ := i
  · simp [tilt,headV,footV,load] at h
    exact (down_rates hn x i h).1.trans (down_rates hn x i h).2
  · simp [tilt,headV,footV,load] at h
    exact (up_rates hn x i h).2.trans (up_rates hn x i h).1

theorem tilt_abs (i : Mark n) (x : State n) : |tilt i x| = |slope i.1 x| := by
  obtain ⟨i,_|_⟩ := i
  · rfl
  · exact abs_sub_comm _ _

theorem tilt_sum (f : ℝ → ℝ) (x : State n) :
    ∑ i, f (tilt i x) = ∑ j, (f (-slope j x) + f (slope j x)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,slope,neg_sub]
  rfl

theorem tilt_step (i a : Mark n) (x : State n) :
    tilt i (update x a) - tilt i x = votes x (headV i) a - votes x (footV i) a := by
  simp only [tilt,update,load_job,votes]
  simp only [eq_comm (a := pick x a)]
  ring

theorem tilt_change (i a : Mark n) (x : State n) :
    |tilt i (update x a) - tilt i x| ≤ 1 := by
  rw [tilt_step]
  unfold votes
  split_ifs <;> norm_num

theorem tilt_drift (hn : 3 ≤ n) (i : Mark n) (x : State n) (h : 0 < tilt i x) :
    jobs n (fun a => tilt i (update x a) - tilt i x) ≤ 0 := by
  simp only [tilt_step,jobs_sum,sum_sub_distrib,votes_sum]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (tilted_rates hn i x h)) (by positivity)

theorem tilt_noise (hn : 3 ≤ n) (i : Mark n) (x : State n) :
    jobs n (fun a => (tilt i (update x a) - tilt i x)^2) ≤ 4/n := by
  have hp := NeZero.pos n
  have h (a) : (tilt i (update x a) - tilt i x)^2 ≤ votes x (headV i) a + votes x (footV i) a := by
    rw [tilt_step]
    unfold votes
    split_ifs <;> norm_num
  have ht := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib,votes_sum,votes_sum] at ht
  have ht' : ∑ a, (tilt i (update x a) - tilt i x)^2 ≤ 8 := by
    unfold rate at ht
    linarith only [ht,four_marks hn x (headV i),four_marks hn x (footV i)]
  rw [jobs_sum,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg n)]

end
end RingGap
