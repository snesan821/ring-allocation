import Survival

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def tail (K : ℝ) (g : ℝ) := if K < |g| then |g| else 0
def tails (K : ℝ) (x : State n) := ∑ i, tail K (slope i x)
def localTail (K : ℝ) (i : Mark n) (x : State n) :=
  tail K (slope i.1 x) + tail K (slope (i.1+1) x)

theorem tail_pos (K g : ℝ) : 0 ≤ tail K g := by unfold tail; split <;> simp

theorem local_pos (K : ℝ) (i : Mark n) (x : State n) : 0 ≤ localTail K i x :=
  add_nonneg (tail_pos _ _) (tail_pos _ _)

theorem local_total (K : ℝ) (x : State n) : ∑ i, localTail K i x = 4 * tails K x := by
  have ht : ∑ i, tail K (slope (i+1) x) = tails K x :=
    Equiv.sum_comp (Equiv.addRight 1) (fun j => tail K (slope j x))
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,localTail,sum_add_distrib,ht]
  unfold tails
  ring

theorem height_bound (x : State n) (i : Fin n) :
    barrier (i,true) x ≤ |slope i x| + |slope (i+1) x| := by
  simp only [barrier,height,↓reduceIte,slope,load,Int.cast_add,Int.cast_max,
    Int.cast_sub,Int.cast_zero]
  exact add_le_add (max_le (by linarith [neg_le_abs ((x i:ℝ) - x (i+1))]) (abs_nonneg _))
    (max_le (le_abs_self _) (abs_nonneg _))

theorem small_or_tail {K : ℝ} (hk : 1 ≤ K) (i : Mark n) (x : State n) :
    barrier i x ≤ 2*K ∨ K ≤ localTail K i x := by
  obtain ⟨i,_|_⟩ := i
  · left
    simp only [barrier,Bool.false_eq_true,↓reduceIte]
    split <;> linarith
  by_cases ha : K < |slope i x|
  · right
    change K ≤ tail K (slope i x) + tail K (slope (i+1) x)
    rw [tail,ite_eq_left ha]
    exact ha.le.trans (le_add_of_nonneg_right (tail_pos _ _))
  by_cases hb : K < |slope (i+1) x|
  · right
    change K ≤ tail K (slope i x) + tail K (slope (i+1) x)
    rw [tail,tail,ite_eq_left hb]
    exact hb.le.trans (le_add_of_nonneg_left (tail_pos K (slope i x)))
  left
  linarith [height_bound x i]

theorem second_half (hn : 3 ≤ n) (i : Mark n) {K : ℝ} (hk : 1 ≤ K)
    (b : ℕ) (hb : (b:ℝ) = n * (128*K)^2) (x : State n) :
    K * survive i b x ≤ K/8 + localTail K i x := by
  rcases small_or_tail hk i x with h|h
  · linarith only [hk,local_pos K i x,h,survive_bound hn i b x (by linarith) hb]
  · linarith [mul_le_of_le_one_right (show 0 ≤ K by linarith) (survive_unit i b x).2]

theorem split_miss (hn : 3 ≤ n) (i : Mark n) {K : ℝ} (hk : 1 ≤ K)
    (a b : ℕ) (hb : (b:ℝ) = n * (128*K)^2) (x : State n) :
    K * survive i (a+b) x ≤ K/8 * survive i a x + chain a x (localTail K i) := by
  induction a generalizing x with
  | zero =>
    rw [zero_add,survive,mul_one]
    exact second_half hn i hk b hb x
  | succ a ih =>
    rw [Nat.succ_add,survive,survive,chain_succ]
    split
    · rw [mul_zero,mul_zero,zero_add]
      exact Avg.ge _ fun _ => Avg.ge _ (local_pos K i)
    · have h := (jobs n).mono fun j => ih (update x j)
      rwa [Avg.scale,Avg.add,Avg.scale] at h

def misses (k : ℕ) (x : State n) := ∑ i, survive i k x

theorem split_total (hn : 3 ≤ n) (E : Avg (State n)) {K : ℝ} (hk : 1 ≤ K)
    (a b : ℕ) (hb : (b:ℝ) = n * (128*K)^2) :
    K*E (misses (a+b)) ≤ K/8 * E (misses a) + 4 * after E a (tails K) := by
  have h (x : State n) : K * misses (a+b) x ≤ K/8 * misses a x + 4*chain a x (tails K) := by
    have hs := sum_le_sum (s := univ) fun i _ => split_miss hn i hk a b hb x
    rw [← mul_sum,sum_add_distrib,← mul_sum,← Avg.sum] at hs
    simp only [local_total,Avg.scale] at hs
    exact hs
  have ht := E.mono h
  rwa [Avg.scale,Avg.add,Avg.scale,Avg.scale] at ht

end
end RingGap
