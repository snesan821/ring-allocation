import Oriented

/-! On a valley bounded by two strict slopes, the interior has excess
arrival rate one. Use the left endpoint as reference to localize the test. -/
namespace RingGap.Valley
noncomputable section
open Finset
open scoped Fin.NatCast
variable {n : ℕ} [NeZero n]

def pol (b : Bool) : ℝ := if b then -1 else 1

def area (i : Fin n) (d : ℕ) (b : Bool) (x : State n) :=
  pol b * ∑ k ∈ range d, (load i x - load (i+(k:Fin n)+1) x)

theorem vertex_change (i : Fin n) (a : Mark n) (x : State n) :
    load i (update x a) - load i x = votes x i a := by
  simp [update,load_job,votes,eq_comm]

theorem area_change (i : Fin n) (d : ℕ) (b : Bool) (a : Mark n) (x : State n) :
    area i d b (update x a) - area i d b x =
      pol b * ∑ k ∈ range d, (votes x i a - votes x (i+(k:Fin n)+1) a) := by
  rw [area,area,← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by rw [sub_sub_sub_comm,vertex_change,vertex_change]

theorem rate_diff (hn : 3 ≤ n) (x : State n) (i : Fin n) :
    rate x (i+1) = 2 + pref (x (i+1)) (x (i+1+1)) - pref (x i) (x (i+1)) := by
  rw [rate_eq hn,add_sub_cancel_right]
  unfold pref
  split_ifs <;> first | norm_num1; done | omega

theorem arc_rate (hn : 3 ≤ n) (x : State n) (i : Fin n) (d : ℕ) :
    ∑ k ∈ range d, rate x (i+(k:Fin n)+1) =
      2*d + pref (x (i+d)) (x (i+d+1)) - pref (x i) (x (i+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,rate_diff hn,Nat.cast_succ,Nat.cast_succ,← add_assoc i]
    ring

theorem area_drift (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool) (x : State n)
    (hl : 0 < tilt (i,b) x) (hr : 0 < tilt (i+(d:Fin n),!b) x) :
    (n:ℝ)*jobs n (fun a => area i d b (update x a) - area i d b x) ≤ -1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  simp only [area_change,jobs_sum,← mul_sum]
  rw [sum_comm (s := (univ : Finset (Mark n))) (t := range d)]
  simp only [sum_sub_distrib,votes_sum,sum_const,card_range,nsmul_eq_mul,arc_rate hn]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  cases b
  · simp [tilt,headV,footV,load] at hl hr
    have h := mul_le_mul_of_nonneg_left (down_rates hn x i hl).1 (Nat.cast_nonneg (α := ℝ) d)
    simp [pol,pref,hl.ne',not_lt.mpr hl.le,hr]
    linarith only [mul_le_mul_of_nonneg_left h np.le]
  · simp [tilt,headV,footV,load] at hl hr
    have h := mul_le_mul_of_nonneg_left (up_rates hn x i hl).1 (Nat.cast_nonneg (α := ℝ) d)
    simp [pol,pref,hr.ne',not_lt.mpr hr.le,hl]
    linarith only [mul_le_mul_of_nonneg_left h np.le]

theorem area_noise (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool) (x : State n) :
    (n:ℝ)*jobs n (fun a => (area i d b (update x a) - area i d b x)^2) ≤ 4*(d:ℝ)^2 := by
  have step (a : Mark n) : (area i d b (update x a) - area i d b x)^2 ≤
      d * ∑ k ∈ range d, (votes x i a + votes x (i+(k:Fin n)+1) a) := by
    rw [area_change,mul_pow,show pol b ^ 2 = 1 by cases b <;> norm_num [pol],one_mul]
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range d)
      (r := fun k => votes x i a - votes x (i+(k:Fin n)+1) a)
      (f := fun _ => (1:ℝ)) (g := fun k => votes x i a + votes x (i+(k:Fin n)+1) a)
      (by simp) (fun _ _ => by unfold votes; split_ifs <;> norm_num)
      (fun _ _ => by unfold votes; split_ifs <;> norm_num)
    simpa using h
  have h := sum_le_sum (s := univ) fun a _ => step a
  rw [← mul_sum,sum_comm] at h
  have hv (j) : rate x j ≤ 4 := by
    unfold rate
    exact_mod_cast four_marks hn x j
  have ht := sum_le_sum (s := range d) fun k _ =>
    add_le_add (hv i) (hv (i+(k:Fin n)+1))
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  simp only [sum_add_distrib,votes_sum] at h ht
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [jobs_sum,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d))) np.le]

end
end RingGap.Valley
