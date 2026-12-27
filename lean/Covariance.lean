import Split

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def coupled (E : Avg (State n)) := lawAt splitKernel (independent E)
def forecast (k : ℕ) (x : State n) := avgVec (slow k x) Z

theorem coupled_first (E : Avg (State n)) (k : ℕ) (f : State n → ℝ) :
    coupled E k (fun z => f z.1) = later E k f := by
  rw [coupled,law_eq,ind_eq]
  simp only [split_left,Avg.const]
  rfl

theorem initial_dist (H : ℕ) [NeZero H] :
    independent (start H n) dist = 2 * sqM (start H n) :=
  ind_distance (start H n) Z (after_Z H 0)

theorem forecast_loss (H : ℕ) [NeZero H] (k : ℕ) :
    2 * start H n (fun x => norm2 (forecast k x)) ≤ coupled (start H n) k dist := by
  rw [coupled,law_eq,← ind_distance (start H n) (forecast k) (later_Z H k)]
  refine Avg.mono _ fun p => ?_
  let z := fun q : PairState n => Z q.1 - Z q.2
  have he : forecast k p.1 - forecast k p.2 = avgVec (evolve splitKernel k p) z := by
    funext i
    simp only [avgVec,z,forecast,Pi.sub_apply,Avg.sub]
    rw [split_left k p (fun x => Z x i),split_right k p (fun x => Z x i)]
  rw [he]
  exact norm2_jensen _ _

theorem drift_cov (H : ℕ) [NeZero H] (k : ℕ) :
    (∑ j ∈ range k, coupled (start H n) j losses) / (2*n:ℝ) ≤
      2 * (sqM (start H n) - sqM (later (start H n) k) +
      start H n (fun x => noise (slow k x))) := by
  have h := drift_sum _ (independent (start H n)) _ _ split_drift k
  simp only [div_eq_mul_inv,Avg.right,← sum_mul,initial_dist] at h
  have hh := forecast_loss (n := n) H k
  have he : start H n (fun x => noise (slow k x)) = sqM (later (start H n) k) -
      start H n (fun x => norm2 (forecast k x)) := by
    simp only [noise,Avg.sub]
    rfl
  rw [he,div_eq_mul_inv]
  unfold coupled at *
  linarith only [h,hh]

-- A shift can lose only the early terms of the finite average.
theorem sq_step (x : State n) :
    chain 1 x (fun y => norm2 (Z y)) ≤ norm2 (Z x) + 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hp
  rw [← Avg.scale,mul_add,Z_sq,mul_one]
  simp only [Z_sq]
  rw [drift]
  linarith only [show 0 ≤ variation x from sum_nonneg fun i _ => abs_nonneg _]

theorem sq_flat (i : ℕ) : chain i (0 : State n) (fun y => norm2 (Z y)) ≤ i := by
  induction i with
  | zero =>
    change norm2 (Z (0 : State n)) ≤ _
    simp [norm2,Z,mass,load]
  | succ i ih =>
    rw [compose,Nat.cast_succ]
    have h := (chain i (0 : State n)).mono sq_step
    rw [Avg.add,Avg.const] at h
    exact h.trans (add_le_add ih le_rfl)

theorem sq_debit (H : ℕ) [NeZero H] (k : ℕ) :
    sqM (start H n) - sqM (later (start H n) k) ≤ (k:ℝ)^2 / H := by
  apply sub_le_comm.mp
  refine later_ge _ fun j hj => ?_
  let f := fun y : State n => norm2 (Z y)
  change start H n f - _ ≤ after (start H n) j f
  rw [sub_le_comm,← neg_sub,shift_cost,← neg_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  have hl : 0 ≤ ∑ i ∈ range j, chain (H+i) 0 f := sum_nonneg fun _ _ => Avg.ge _ fun _ => norm2_pos _
  have hu : ∑ i ∈ range j, chain i 0 f ≤ ∑ _i ∈ range j, (k:ℝ) :=
    sum_le_sum fun i hi => (sq_flat i).trans (Nat.cast_le.mpr ((mem_range.mp hi).le.trans hj))
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  linarith only [hu,hl,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg (α := ℝ) k)]

end
end RingGap
