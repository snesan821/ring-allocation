import DistanceSum

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n M m j : ℕ} [NeZero n] {E : Avg (State n)} {D : ℝ}
    {f : List (State n) → ℝ}

theorem first_list {r k : ℕ} (h : r ≤ k) (x : State n) (f : List (State n) → ℝ) :
    history k x (fun t => f (t.1.take r)) = history r x (fun t => f t.1) := by
  induction r generalizing x k f with
  | zero =>
    simp only [List.take_zero,Avg.const]
    rfl
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [history_succ,history_succ]
      exact Avg.eq _ fun i => ih (by omega) (update x i) (fun xs => f (x::xs))

theorem list_sum (E : Avg (State n)) (k : ℕ) (f : List (State n) → ℝ) :
    lists E (2*k) (windowSum k f) = ∑ s ∈ range k, lists E (k+s) f := by
  unfold windowSum
  rw [Avg.sum]
  apply sum_congr rfl
  intro s hs
  have ht := mem_range.mp hs
  exact E.eq fun x => first_list (k := 2*k) (r := k+s) (by omega) x f

theorem dyadic_sum (E : Avg (State n)) (L : ℕ) (f : List (State n) → ℝ) :
    ∑ s ∈ range (2^L), lists E s f =
      f [] + ∑ i ∈ range L, lists E (2*2^i) (windowSum (2^i) f) := by
  induction L with
  | zero =>
    rw [pow_zero,sum_range_one,range_zero,sum_empty,add_zero]
    exact E.const (f [])
  | succ L ih =>
    rw [pow_succ',two_mul,sum_range_add,ih,sum_range_succ,list_sum,add_assoc]

theorem Gain.total (hd : 1 ≤ D) (h : Gain E (2*M) D)
    (hf : Probe n j f) (hm : m ≤ M) (hu : ((j:ℝ)+1)^8 ≤ D*(n:ℝ)^2) :
    ((j:ℝ)+1)^8 * ∑ s ∈ range m, lists E s f ≤ 8*D*(n:ℝ)^2 := by
  have hp (s : ℕ) : 0 ≤ lists E s f := Avg.ge _ fun _ => (hf.bounds _).1
  have he := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_pow_clog
    (by decide : 1 < 2) m)) (fun s _ _ => hp s)
  rw [dyadic_sum] at he
  have hn : 0 ≤ D := zero_le_one.trans hd
  have ht := weighted_sum (center n) j (Nat.clog 2 m)
    (F := fun i => lists E (2*2^i) (windowSum (2^i) f))
    (show 0 ≤ D*(n:ℝ)^2 by positivity)
    (fun i => Avg.ge _ (window_pos (fun xs => (hf.bounds xs).1) _))
    fun i hi => h j f hf i (Nat.mul_le_mul_left 2 ((Nat.pow_lt_of_lt_clog hi).le.trans hm))
  have hf' : f [] ≤ 4 := by linarith only [(hf.bounds []).2,peak_unit ([] : List (State n))]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((j:ℝ)+1)^8 by positivity),ht,
    mul_le_mul_of_nonneg_left hf' (show 0 ≤ ((j:ℝ)+1)^8 by positivity),hu]

end
end RingGap.Sharp
