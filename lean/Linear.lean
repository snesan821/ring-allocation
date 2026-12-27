import Drift

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem compose (a b : ℕ) (x : State n) (f : State n → ℝ) :
    chain (a+b) x f = chain a x (fun y => chain b y f) := by
  simp only [chain_eq,Function.iterate_add_apply]

theorem step_drift (a : ℕ) (x : State n) :
    chain (a+1) x V = chain a x V + n - 1 - chain a x variation := by
  rw [compose]
  simp only [drift, Avg.sub, Avg.const, Avg.add]

theorem initial_drift (m : ℕ) :
    ∑ k ∈ range m, chain k (0 : State n) variation =
      (m:ℝ)*(n-1:ℝ) - chain m (0 : State n) V := by
  induction m with
  | zero =>
    rw [sum_range_zero,Nat.cast_zero,zero_mul]
    change 0 = 0 - V (0 : State n)
    simp [V,mass,quad,load]
  | succ m ih =>
    rw [sum_range_succ,ih,step_drift,Nat.cast_succ]
    ring

theorem time_sum (m : ℕ) :
    ∑ k ∈ range m, chain k (0 : State n) gap ≤ (m:ℝ)*(n-1:ℝ) := by
  refine (sum_le_sum (fun i _ => (chain i (0 : State n)).mono gap_variation)).trans ?_
  rw [initial_drift]
  exact sub_le_self _ (Avg.ge _ V_pos)

theorem linear (k : ℕ) :
    P^[k] gap (0 : State n) ≤ 2*((n:ℝ)-1) := by
  by_cases h : k = 0
  · subst k
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have he : gap (0 : State n) = 0 := by
      obtain ⟨i,j,e⟩ := gap_pair (0 : State n)
      simp [e,load]
    rw [Function.iterate_zero_apply,he]
    linarith
  let g := fun i => chain i (0 : State n) gap
  have hs (i : ℕ) : P^[k] gap (0 : State n) ≤ g (k+i) + g i := by
    unfold g
    rw [Nat.add_comm,compose,← Avg.add]
    exact Avg.ge _ fun x => sandwich x k
  have ht := sum_le_sum (s := range k) fun i _ => hs i
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,add_comm,← sum_range_add g] at ht
  have hu := ht.trans (time_sum (n := n) (k+k))
  rw [Nat.cast_add] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
  linarith only [hu]

end
end RingGap
