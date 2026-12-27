import Sandwich

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem hist_mono (m : ℕ) (x : State n) {f g : History n → ℝ}
    (h : ∀ t, t.1.length = m → f t ≤ g t) : history m x f ≤ history m x g := by
  induction m generalizing x f g with
  | zero => exact h ([],x) rfl
  | succ m ih =>
    rw [history_succ,history_succ]
    exact Avg.mono _ fun _ => ih _ fun t ht => h _ (congrArg Nat.succ ht)

theorem cost_sum (B : ℕ → State n → ℝ) (m : ℕ) (x : State n) :
    cost B m x = ∑ k ∈ range m, chain (m-1-k) x (B k) := by
  induction m generalizing x with
  | zero => rw [sum_range_zero]; rfl
  | succ m ih =>
    rw [cost_succ,sum_range_succ,add_comm]
    simp only [ih,Avg.sum,Nat.add_sub_cancel,Nat.sub_self]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hh : m-k = m-1-k+1 := by have := mem_range.mp hk; omega
    rw [hh,chain_succ]

-- Average over the first m-1-k jobs, skip the current job and run the
-- k-job base path. No invariance condition is imposed on the initial law.
def block (E : Avg (State n)) (m k : ℕ) : Avg (History n) :=
  E.bind fun x => (chain (m-1-k) x).bind (history k)

theorem block_mono (E : Avg (State n)) (m k : ℕ) {f g : History n → ℝ}
    (h : ∀ t, t.1.length = k → f t ≤ g t) : block E m k f ≤ block E m k g :=
  E.mono fun x => (chain (m-1-k) x).mono fun y => hist_mono k y h

def allowance (E : Avg (State n)) (m : ℕ) (B : ℝ) : Prop :=
  ∀ k < m, block E m k (fun t => idle t.1.reverse 0) ≤ 2*n*k*B

def forwardTime (E : Avg (State n)) (m : ℕ) (B : ℝ) : Prop :=
  ∀ k < m, block E m k (fun t => idle t.1 0) ≤ 2*n*k*B

theorem budget_sum (E : Avg (State n)) (m : ℕ) :
    E (cost budget m) = ∑ k ∈ range m, 16 * block E m k (fun t => worst t.1.reverse) / (2*n:ℝ) := by
  change E (fun x => cost budget m x) = _
  simp only [cost_sum, Avg.sum]
  unfold budget
  simp only [div_eq_mul_inv,Avg.right,Avg.scale]
  rfl

theorem total_sum (E : Avg (State n)) (m : ℕ) :
    E (cost total m) = ∑ k ∈ range m, 4 * block E m k (fun t => traceE t.1) / (2*n:ℝ) := by
  change E (fun x => cost total m x) = _
  simp only [cost_sum, Avg.sum]
  unfold total
  simp only [div_eq_mul_inv,Avg.right,Avg.scale]
  rfl

theorem block_reverse (hn : 3 ≤ n) {E : Avg (State n)} {m : ℕ} {B : ℝ}
    (hb : 1 ≤ B) (h : allowance E m B) (k : ℕ) (hk : k < m) :
    16 * block E m k (fun t => worst t.1.reverse) / (2*n:ℝ) ≤ 32768*B/((k:ℝ)+1) := by
  have hp := NeZero.pos n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hw := (block E m k).le (fun t => worst_bound t.1.reverse)
  have hh := block_mono E m k (f := fun t => (k:ℝ)^2 * worst t.1.reverse)
    (g := fun t => 1024 * idle t.1.reverse 0) fun t ht => by
      simpa only [List.length_reverse,ht] using reverse_decay hn t.1.reverse
  rw [Avg.scale,Avg.scale] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnB : (n:ℝ) ≤ n*B := le_mul_of_one_le_right (by positivity) hb
  by_cases hz : k = 0
  · subst k
    norm_num
    linarith only [hw,hn',hnB]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hp' : (0:ℝ) < k := by linarith
  have ha : (k:ℝ) * block E m k (fun t => worst t.1.reverse) ≤ 2048*(n:ℝ)*B := by
    apply le_of_mul_le_mul_left _ hp'
    linarith only [hh,h k hk]
  have h0 := (block E m k).ge (fun t => worst_nonneg t.1.reverse)
  linarith only [ha,mul_le_mul_of_nonneg_right hk' h0]

end
end RingGap
