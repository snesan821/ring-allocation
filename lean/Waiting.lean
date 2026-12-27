import Runs

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

def expectedRuns (k : ℕ) (x : State n) := history k x fun t => runs t.1
def expectedFront (k : ℕ) (x : State n) := history k x fun t => ∑ i, front t.1 i

theorem runs_step (k : ℕ) (x : State n) :
    expectedRuns (k+1) x = expectedFront (k+1) x + chain 1 x (expectedRuns k) := by
  simp only [expectedRuns,expectedFront,history_succ]
  rw [chain_succ,← Avg.add]
  refine Avg.eq _ fun i => ?_
  simp only [runs,Avg.add]
  rfl

/-- Only the part of a wait longer than one job per vertex costs a logarithm. -/
def logT (n m : ℕ) := 1 + log (max ((m:ℝ)/n) 1)

theorem logT_one (n m : ℕ) : 1 ≤ logT n m :=
  le_add_of_nonneg_right (log_nonneg (le_max_right _ _))

theorem logT_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : logT n a ≤ logT n b :=
  add_le_add le_rfl (log_le_log (by positivity)
    (max_le_max (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg n)) le_rfl))

theorem logT_le (n m : ℕ) [NeZero n] [NeZero m] : logT n m ≤ logN m := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact add_le_add le_rfl (log_le_log (by positivity)
    (max_le (div_le_self (by positivity) hn) (by exact_mod_cast NeZero.pos m)))

theorem front_cost (hn : 3 ≤ n) {E : Avg (State n)} {M : ℕ} {A : ℝ}
    (ha : 1 ≤ A) (tail' : TailBound E M A) (j k : ℕ) (h : j+k ≤ M) :
    after E j (expectedFront k) ≤ 262144 * (n:ℝ)^2 * A * logT n M := by
  let C := 262144 * (n:ℝ)^2 * A
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hc : 0 ≤ C := by unfold C; have : 0 ≤ A := zero_le_one.trans ha; positivity
  have aux (m : ℕ) (hm : j+m ≤ M) :
      ∑ l ∈ range m, after E j (misses (l+1)) ≤ C * logT n m := by
    induction m with
    | zero => simpa only [range_zero,sum_empty] using
        mul_nonneg hc (zero_le_one.trans (logT_one n 0))
    | succ m ih =>
      by_cases small : m < n
      · have ht := sum_le_sum (s := range (m+1)) fun l _ =>
          (after E j).le (misses_unit (l+1))
        rw [sum_const,card_range,nsmul_eq_mul] at ht
        refine ht.trans (le_trans ?_ (le_mul_of_one_le_right hc (logT_one n _)))
        unfold C
        linarith only [mul_le_mul_of_nonneg_right
          (show ((m+1:ℕ):ℝ) ≤ n by exact_mod_cast small) hp.le,
          mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
      have hn' : (n:ℝ) ≤ m := by exact_mod_cast le_of_not_gt small
      have mp : 0 < (m:ℝ) := hp.trans_le hn'
      have step : 1/((m:ℝ)+1) ≤ logT n (m+1) - logT n m := by
        have ht := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
        rw [log_div mp.ne' (by positivity)] at ht
        have he : (m:ℝ)/(m+1) + 1/(m+1) = 1 := by rw [← add_div,div_self (by positivity)]
        rw [logT,logT,Nat.cast_succ,max_eq_left ((one_le_div hp).mpr (by linarith)),
          max_eq_left ((one_le_div hp).mpr hn'),log_div (by positivity) hp.ne',
          log_div mp.ne' hp.ne']
        linarith
      have ht : after E j (misses (m+1)) ≤ C * (1/((m:ℝ)+1)) := by
        rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm,← Nat.cast_succ]
        exact miss_length hn ha tail' _ _ hm
      rw [sum_range_succ]
      linarith only [ih (by omega),ht,mul_le_mul_of_nonneg_left step hc]
  change after E j (fun x => expectedFront k x) ≤ _
  simp only [expectedFront,fronts]
  rw [Avg.sum]
  exact (aux k h).trans (mul_le_mul_of_nonneg_left (logT_mono n (by omega : k ≤ M)) hc)

theorem runs_cost (hn : 3 ≤ n) {E : Avg (State n)} {M : ℕ} {A : ℝ}
    (ha : 1 ≤ A) (tail' : TailBound E M A) (j k : ℕ) (h : j+k ≤ M) :
    after E j (expectedRuns k) ≤ k * (262144 * (n:ℝ)^2 * A * logT n M) := by
  induction k generalizing j with
  | zero =>
    have hh : expectedRuns (n := n) 0 = fun _ => 0 := rfl
    rw [hh,Avg.const,Nat.cast_zero,zero_mul]
  | succ k ih =>
    change after E j (fun x => expectedRuns (k+1) x) ≤ _
    simp only [runs_step,Avg.add,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm]
    apply add_le_add _ (front_cost hn ha tail' _ _ h)
    change after (after E j) 1 (expectedRuns k) ≤ _
    rw [after_compose]
    exact ih _ (by omega)

theorem both_cost (hn : 3 ≤ n) {E : Avg (State n)} {M : ℕ} {A : ℝ}
    (ha : 1 ≤ A) (tail' : TailBound E M A) (m : ℕ) (hm : m ≤ M) :
    forwardTime E m (262145*n*A*logT n M) ∧ allowance E m (262145*n*A*logT n M) := by
  have aux (k : ℕ) (hk : k < m) (f : History n → ℝ)
      (h : ∀ t, f t ≤ 2*n*(t.1.length:ℝ) + runs t.1) :
      block E m k f ≤ 2*n*k*(262145*n*A*logT n M) := by
    have h1 := block_mono E m k (f := f) (g := fun t => 2*n*(k:ℝ) + runs t.1)
      (fun t ht => by simpa only [ht] using h t)
    rw [Avg.add,Avg.const] at h1
    have h2 := runs_cost hn ha tail' (m-1-k) k (by omega)
    change after E (m-1-k) (expectedRuns k) ≤ _ at h2
    change block E m k (fun t => runs t.1) ≤ _ at h2
    have hp : 1 ≤ (n:ℝ)*A*logT n M :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast NeZero.pos n) ha) (logT_one n M)
    have hk' : 0 ≤ (n:ℝ)*k := by positivity
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hp hk',hk']
  exact ⟨fun k hk => aux k hk _ (fun t => (both_runs t.1).1),
    fun k hk => aux k hk _ (fun t => (both_runs t.1).2)⟩

end
end RingGap
