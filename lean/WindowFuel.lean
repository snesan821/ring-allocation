import ColumnsLocal

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k : ℕ} [NeZero n] {R : ℝ}

theorem fee_pos (T : ℕ) (hr : 0 ≤ R) (xs : List (State n)) : 0 ≤ fee T R xs :=
  add_nonneg (by positivity) (long_pos _ _)

theorem fee_rev (T : ℕ) (R : ℝ) (xs : List (State n)) :
    fee T R xs.reverse = fee T R xs := by rw [fee,List.length_reverse,long_rev]; rfl

theorem fee_left (T : ℕ) (hr : 0 ≤ R) (xs ys : List (State n)) :
    fee T R xs ≤ fee T R (xs++ys) := by
  unfold fee
  apply add_le_add (mul_le_mul_of_nonneg_right (by simp) (by positivity))
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc,long_add]
    exact ih.trans (le_add_of_nonneg_right (excess_pos _ _))

theorem fee_right (T : ℕ) (hr : 0 ≤ R) (xs ys : List (State n)) :
    fee T R ys ≤ fee T R (xs++ys) := by
  rw [← fee_rev T R ys,← fee_rev T R (xs++ys),List.reverse_append]
  exact fee_left T hr _ _

theorem fee_prefix (T : ℕ) (hr : 0 ≤ R) (xs : List (State n)) (s : ℕ) :
    fee T R (xs.take s) ≤ fee T R xs := by
  simpa using fee_left T hr (xs.take s) (xs.drop s)

theorem fee_zero (T : ℕ) (xs : List (State n)) :
    fee 0 (2*n) xs ≤ fee T (2*n) xs := by
  have aux (a : Row n) : excess 0 a ≤ excess T a + 2*n*T := by
    have he := sum_le_sum (s := univ) fun i =>
      fun _ => (show max (a i - (0:ℕ)) 0 ≤ max (a i-T) 0 + T by
        push_cast
        exact max_le (by linarith only [le_max_left (a i-T) 0])
          (by linarith only [le_max_right (a i-T) 0,Nat.cast_nonneg (α := ℝ) T]))
    rw [sum_add_distrib,sum_const,card_univ,card_mark,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat (n := 2)] at he
    exact he
  induction xs with
  | nil => simp [fee,longRuns]
  | cons x xs ih =>
    simp only [fee,List.length_cons,Nat.cast_succ,longRuns,Nat.cast_zero] at ih ⊢
    linarith only [ih,aux (front (x::xs))]

theorem idle_fee (xs : List (State n)) : idle xs 0 ≤ fee 0 (2*n) xs := by
  have he : runs xs ≤ longRuns 0 xs := by
    induction xs with
    | nil => exact le_rfl
    | cons _ _ ih =>
      rw [longRuns,runs]
      exact add_le_add (sum_le_sum fun _ _ => by simp) ih
  unfold fee
  push_cast
  linarith only [he,(both_runs xs).1]

def fuel (k : ℕ) (xs : List (State n)) := 10000*fee 0 (2*n) xs / k

theorem fuel_pos (k : ℕ) (xs : List (State n)) : 0 ≤ fuel k xs :=
  div_nonneg (mul_nonneg (by norm_num) (fee_pos 0 (by positivity) _)) (by positivity)

theorem funded (hn : 3 ≤ n) (hk : 0 < k) {xs ys : List (State n)}
    (hy : k ≤ 3*ys.length) (he : fee 0 (2*n) ys ≤ fee 0 (2*n) xs) :
    k*worst ys ≤ fuel k xs := by
  rw [fuel,le_div_iff₀ (by positivity)]
  have hd : (k:ℝ) ≤ 3*ys.length := by exact_mod_cast hy
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg k) hd 2) (worst_nonneg ys),
    reverse_decay hn ys,idle_fee ys,he,fee_pos 0 (by positivity : (0:ℝ) ≤ 2*n) xs]

end
end RingGap.Sharp
