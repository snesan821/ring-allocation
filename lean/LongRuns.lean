import DyadicWait

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def excess (T : ℕ) (a : Row n) := ∑ i, max (a i - T) 0

def longRuns (T : ℕ) : List (State n) → ℝ
  | [] => 0
  | x :: xs => excess T (front (x::xs)) + longRuns T xs

theorem full_front (i : Mark n) (xs : List (State n))
    (h : ∀ x ∈ xs, ¬hit around (pick x) i) : front xs i = xs.length := by
  induction xs with
  | nil => simp [front]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [front,ite_eq_right h.1,ih h.2,List.length_cons,Nat.cast_succ]

theorem extra_front_add (T : ℕ) (xs : List (State n)) (x : State n) (i : Mark n) :
    max (front (xs++[x]) i - T) 0 - max (front xs i - T) 0 =
    if ∀ y ∈ xs++[x], ¬hit around (pick y) i then
      max ((xs.length:ℝ)+1-T) 0 - max ((xs.length:ℝ)-T) 0 else 0 := by
  rw [front_add]
  split
  next h => rw [full_front i xs (fun y hy => h y (List.mem_append_left _ hy))]
  simp

theorem long_add (T : ℕ) (xs : List (State n)) (x : State n) :
    longRuns T (xs ++ [x]) = longRuns T xs + excess T (front (x::xs.reverse)) := by
  induction xs with
  | nil => simp [longRuns]
  | cons y ys ih =>
    rw [List.cons_append,longRuns,ih,longRuns,List.reverse_cons]
    have h (i : Mark n) :
        max (front ((y::ys)++[x]) i - T) 0 - max (front (y::ys) i - T) 0 =
        max (front ((x::ys.reverse)++[y]) i - T) 0 - max (front (x::ys.reverse) i - T) 0 := by
      rw [extra_front_add,extra_front_add,List.length_cons,List.length_cons,List.length_reverse]
      simp only [List.forall_mem_cons,List.forall_mem_append,List.mem_reverse]
      split_ifs <;> tauto
    have he := sum_congr (s₁ := univ) rfl fun i _ => h i
    rw [sum_sub_distrib,sum_sub_distrib,List.cons_append,List.cons_append] at he
    unfold excess
    linarith only [he]

theorem long_rev (T : ℕ) (xs : List (State n)) : longRuns T xs.reverse = longRuns T xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons,long_add,List.reverse_reverse,ih,longRuns,add_comm]

def penalty (T : ℕ) : List (State n) → Row n → ℝ
  | [], _ => 0
  | x::xs, a => excess T a + penalty T xs (age x a)

omit [NeZero n] in
theorem excess_pos (T : ℕ) (a : Row n) : 0 ≤ excess T a := sum_nonneg fun _ _ => le_max_right _ _

theorem penalty_pos (T : ℕ) (xs : List (State n)) (a : Row n) : 0 ≤ penalty T xs a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (excess_pos _ _) (ih _)

theorem age_front (x : State n) (ys : List (State n)) :
    age x (front ys) = front (x::ys) := by
  ext i
  rw [age,older,front]

theorem penalty_le (T : ℕ) (xs : List (State n)) : penalty T xs 0 ≤ longRuns T xs := by
  have aux (ys : List (State n)) :
      penalty T xs (front ys.reverse) + longRuns T ys ≤
        excess T (front ys.reverse) + longRuns T (ys++xs) := by
    induction xs generalizing ys with
    | nil =>
      rw [penalty,zero_add,List.append_nil]
      exact le_add_of_nonneg_left (excess_pos _ _)
    | cons x xs ih =>
      have ht := ih (ys++[x])
      simp only [long_add,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.append_assoc] at ht
      rw [penalty,age_front]
      linarith only [ht]
  simpa [longRuns,show front ([] : List (State n)) = 0 from rfl,excess] using aux []

end
end RingGap.Sharp
