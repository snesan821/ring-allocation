import LongRuns

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem excess_mean (i : Mark n) (k T : ℕ) (x : State n) :
    history k x (fun t => max (front t.1 i - T) 0) =
      ∑ l ∈ range (k-T), survive i (T+l+1) x := by
  induction k generalizing T x with
  | zero => simp [history,Avg.point,front]
  | succ k ih =>
    rw [history_succ]
    cases T with
    | zero =>
      have hf (xs : List (State n)) : 0 ≤ front xs i := by
        induction xs with
        | nil => exact le_rfl
        | cons x xs h => rw [front]; split <;> linarith
      simp only [Nat.cast_zero,sub_zero,max_eq_left (hf _),Nat.sub_zero,Nat.zero_add]
      rw [← front_mean,history_succ]
    | succ T =>
      rw [Nat.succ_sub_succ_eq_sub]
      by_cases h : hit around (pick x) i
      · simp only [front,ite_eq_left h,zero_sub,max_eq_right
          (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) (T+1))),Avg.const,survive,sum_const_zero]
      have he (j : ℕ) : T+1+j = T+j+1 := by omega
      simp only [front,ite_eq_right h,Nat.cast_succ,add_sub_add_right_eq_sub,ih,Avg.sum,
        he,survive]

theorem excess_total (k T : ℕ) (x : State n) :
    history k x (fun t => excess T (front t.1)) =
      ∑ l ∈ range (k-T), misses (T+l+1) x := by
  simp only [excess,Avg.sum,excess_mean,misses]
  rw [sum_comm]

def averageLong (T k : ℕ) (x : State n) := history k x fun t => longRuns T t.1

theorem average_step (T k : ℕ) (x : State n) :
    averageLong T (k+1) x = (∑ l ∈ range (k+1-T), misses (T+l+1) x) +
      chain 1 x (averageLong T k) := by
  rw [← excess_total]
  simp only [averageLong,history_succ]
  rw [chain_succ,← Avg.add]
  refine Avg.eq _ fun i => ?_
  simp only [longRuns,Avg.add]
  rfl

theorem aggregate {E : Avg (State n)} {M T : ℕ} {B : ℝ}
    (hh : ∀ j k, j+k ≤ M →
      ∑ l ∈ range (k-T), after E j (misses (T+l+1)) ≤ B)
    (j k : ℕ) (hj : j+k ≤ M) :
    after E j (averageLong T k) ≤ k*B := by
  induction k generalizing j with
  | zero =>
    rw [show averageLong (n := n) T 0 = fun _ => 0 from rfl,Avg.const,Nat.cast_zero,zero_mul]
  | succ k ih =>
    change after E j (fun x => averageLong T (k+1) x) ≤ _
    simp only [average_step,Avg.add,Avg.sum,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm]
    apply add_le_add _ (hh _ _ hj)
    change after (after E j) 1 (averageLong T k) ≤ _
    rw [after_compose]
    exact ih _ (by omega)

end
end RingGap.Sharp
