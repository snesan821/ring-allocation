import Reduction

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem jobs_relabel (p : Equiv.Perm (Mark n)) (f : Mark n → ℝ) :
    jobs n (fun a => f (p a)) = jobs n f := by
  rw [jobs_sum,jobs_sum,Equiv.sum_comp p f]

def turn (i : Fin n) (x : State n) : State n := fun j => x (j+i)
def move (i : Fin n) : Equiv.Perm (Mark n) :=
  Equiv.prodCongr (Equiv.addRight i) (Equiv.refl _)

theorem rotate_update (i : Fin n) (x : State n) (a : Mark n) :
    update (turn i x) a = turn i (update x (move i a)) := by
  have hh : pick (turn i x) a + i = pick x (move i a) := by
    have he : a.1 + 1 + i = a.1 + i + 1 := by ac_rfl
    simp [pick,turn,move,he,ite_add]
  funext j
  simp only [update,addJob,turn,← hh,add_left_inj]

theorem rotate_chain (i : Fin n) (m : ℕ) (x : State n) (f : State n → ℝ) :
    chain m (turn i x) f = chain m x (fun y => f (turn i y)) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [chain_succ,chain_succ,← jobs_relabel (move i) (fun a =>
      chain m (update x a) (fun y => f (turn i y)))]
    exact Avg.eq _ fun j => by rw [rotate_update,ih]

theorem flat_mean (m : ℕ) : meanRange m (0 : State n) ≤ 0 := by
  have he (v : Fin n) : chain m (0 : State n) (load 0) = chain m 0 (load v) := by
    have h := rotate_chain v m 0 (load 0)
    rw [show turn v 0 = 0 from rfl] at h
    unfold load at h ⊢
    simpa only [turn,zero_add] using h
  refine sup'_le _ _ fun i _ => sup'_le _ _ fun j _ => ?_
  rw [← he i,← he j,sub_self]

theorem budget_trivial (m : ℕ) (x : State n) : budget m x ≤ 16/(n:ℝ) := by
  have h := (history m x).le fun t => worst_bound t.1.reverse
  have hp := NeZero.pos n
  rw [budget,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]

theorem cost_trivial (m : ℕ) (x : State n) : cost budget m x ≤ m * (16/(n:ℝ)) := by
  rw [cost_sum]
  have h := sum_le_sum (s := range m) fun k _ => (chain (m-1-k) x).le (budget_trivial k)
  simpa only [sum_const,card_range,nsmul_eq_mul] using h

/-- An unconditional instance of the proposed rate. -/
theorem early (hn : 3 ≤ n) (m : ℕ) (hm : (m:ℝ) ≤ (n:ℝ)^2*(1+log n)^3) :
    P^[m] gap (0 : State n) ≤ 34 * sqrt n * (1+log n)^2 := by
  have hp := NeZero.pos n
  have h : Avg.point (0 : State n) (cost budget m) ≤ 16*n*logN n^3 := by
    apply (cost_trivial m 0).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold logN
    linarith only [hm]
  have hh := counted hn m _ h
  rw [← chain_eq]
  change chain m (0 : State n) gap ≤ meanRange m 0 + _ at hh
  unfold logN at hh
  linarith only [hh,flat_mean (n := n) m]

end
end RingGap
