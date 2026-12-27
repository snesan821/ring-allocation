import Misses

/-! Count all nonempty missed subintervals, including those touching the
last state. This count is exactly invariant under reversal. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def front : List (State n) → Row n
  | [], _ => 0
  | x :: xs, i => if hit around (pick x) i then 0 else front xs i + 1

def runs : List (State n) → ℝ
  | [] => 0
  | x :: xs => ∑ i, front (x::xs) i + runs xs

theorem front_add (xs : List (State n)) (x : State n) (i : Mark n) :
    front (xs ++ [x]) i = front xs i +
      if ∀ y ∈ xs ++ [x], ¬hit around (pick y) i then 1 else 0 := by
  induction xs with
  | nil => simp [front]
  | cons y ys ih =>
    by_cases h : hit around (pick y) i
    · simp [front,h]
    · simp [front,h,ih,add_right_comm]
      split_ifs <;> grind

theorem runs_add (xs : List (State n)) (x : State n) :
    runs (xs ++ [x]) = runs xs + ∑ i, front (x :: xs.reverse) i := by
  induction xs with
  | nil => simp [runs]
  | cons y ys ih =>
    rw [List.cons_append,runs,ih,runs,List.reverse_cons]
    have h (i : Mark n) :
        front ((y :: ys) ++ [x]) i - front (y::ys) i =
        front ((x :: ys.reverse) ++ [y]) i - front (x :: ys.reverse) i := by
      rw [front_add,front_add,add_sub_cancel_left,add_sub_cancel_left]
      simp only [List.forall_mem_cons,List.forall_mem_append,List.mem_reverse]
      split_ifs <;> tauto
    have h' := sum_congr (s₁ := univ) rfl (fun i _ => h i)
    rw [sum_sub_distrib,sum_sub_distrib,List.cons_append,List.cons_append] at h'
    linarith only [h']

theorem runs_rev (xs : List (State n)) : runs xs.reverse = runs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons,runs_add,List.reverse_reverse,ih,runs,add_comm]

theorem idle_runs (xs : List (State n)) (a : Row n) (ha : ∀ i, 0 ≤ a i) :
    idle xs a ≤ 2*n*(xs.length:ℝ) + runs xs + ∑ i, a i * (front xs i + 1) := by
  induction xs generalizing a with
  | nil => simpa [idle,runs,front] using sum_nonneg (s := univ) (fun i _ => ha i)
  | cons x xs ih =>
    have h (i : Mark n) : age x a i * (front xs i + 1) =
        front (x::xs) i + a i * (front (x::xs) i + 1) - a i := by
      unfold age older
      rw [front]
      split <;> ring
    have h' := ih _ (age_nonneg ha x)
    simp only [h,sum_sub_distrib,sum_add_distrib] at h'
    rw [idle,runs,sum_add_distrib,sum_const,card_univ,card_mark,List.length_cons,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]
    linarith only [h']

theorem both_runs (xs : List (State n)) :
    idle xs 0 ≤ 2*n*(xs.length:ℝ) + runs xs ∧ idle xs.reverse 0 ≤ 2*n*(xs.length:ℝ) + runs xs := by
  constructor
  · simpa using idle_runs xs 0 fun _ => le_rfl
  · simpa [runs_rev] using idle_runs xs.reverse 0 fun _ => le_rfl

theorem front_mean (i : Mark n) (k : ℕ) (x : State n) :
    history k x (fun t => front t.1 i) = ∑ l ∈ range k, survive i (l+1) x := by
  induction k generalizing x with
  | zero => simp [history,Avg.point,front]
  | succ k ih =>
    rw [history_succ,sum_range_succ']
    by_cases h : hit around (pick x) i
    · simp only [front,h,↓reduceIte,survive,Avg.const,sum_const_zero,add_zero]
    · simp only [front,h,↓reduceIte,Avg.add,Avg.const,ih,Avg.sum]
      simp only [survive,h,↓reduceIte,Avg.const]

theorem fronts (k : ℕ) (x : State n) :
    history k x (fun t => ∑ i, front t.1 i) = ∑ l ∈ range k, misses (l+1) x := by
  simp only [Avg.sum,front_mean,misses]
  rw [sum_comm]

end
end RingGap
