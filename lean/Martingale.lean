import Jumps

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def dev (k : ℕ) (x : State n) (v : Fin n) (y : State n) :=
  load v y - chain k x (load v)

def billPath (B : ℕ → State n → ℝ) : ℕ → List (State n) → ℝ
  | k+1, x::xs => B k x + billPath B k xs
  | _, _ => 0

def cost (B : ℕ → State n → ℝ) (k : ℕ) (x : State n) :=
  history k x fun t => billPath B k t.1

theorem cost_succ (B : ℕ → State n → ℝ) (k : ℕ) (x : State n) :
    cost B (k+1) x = B k x + jobs n fun i => cost B k (update x i) := by
  simp only [cost,history_succ,billPath,Avg.add,Avg.const]

theorem hist_end (k : ℕ) (x : State n) (F : State n → ℝ) :
    history k x (fun t => F t.2) = chain k x F := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [history_succ,chain_succ]
    exact Avg.eq _ fun _ => ih _

theorem dev_step (k : ℕ) (x : State n) (v : Fin n) (y : State n) (i : Mark n) :
    dev (k+1) x v y = dev k (update x i) v y + jump k x v i := by
  unfold dev jump
  ring

def mse (k : ℕ) (x : State n) (v : Fin n) :=
  chain k x fun y => (dev k x v y)^2

theorem mse_succ (k : ℕ) (x : State n) (v : Fin n) :
    mse (k+1) x v = vari k x v + jobs n (fun i => mse k (update x i) v) := by
  rw [mse,chain_succ,vari,← Avg.add]
  refine Avg.eq _ fun i => ?_
  have h : chain k (update x i) (dev k (update x i) v) = 0 := by
    unfold dev
    rw [Avg.sub,Avg.const,sub_self]
  simp only [dev_step k x v _ i, add_sq, mul_assoc, Avg.add, Avg.scale, Avg.right, Avg.const, h]
  unfold mse
  ring

theorem variance (hn : 3 ≤ n) (m : ℕ) (x : State n) :
    ∑ v, mse m x v ≤ cost total m x := by
  induction m generalizing x with
  | zero =>
    change (∑ v, (load v x - load v x)^2) ≤ 0
    simp
  | succ m ih =>
    simp only [mse_succ,cost_succ,sum_add_distrib,← Avg.sum]
    exact add_le_add (all_vari hn m x) (Avg.mono _ fun _ => ih _)

open Real

theorem one_exp (hn : 3 ≤ n) (k : ℕ) (x : State n) (v : Fin n) {r : ℝ} (hr : |r| ≤ 1) :
    jobs n (fun i => exp (r * jump k x v i - r^2 * budget k x)) ≤ 1 := by
  have h := (jobs n).mono (f := fun i => exp (r * jump k x v i))
    (g := fun i => 1 + r * jump k x v i + r^2 * jump k x v i ^ 2) fun i => by
      have h' : |r * jump k x v i| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (jump_abs k x v i)
      linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le h')).2]
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,Avg.scale,jump_mean,mul_zero,add_zero] at h
  simp only [exp_sub, div_eq_mul_inv, Avg.right]
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have h' := mul_le_mul_of_nonneg_left (common hn k x v) (sq_nonneg r)
  unfold vari at h'
  linarith only [h,h',add_one_le_exp (r^2 * budget k x)]

def expo (r : ℝ) (m : ℕ) (x : State n) (v : Fin n) (t : History n) :=
  exp (r * dev m x v t.2 - r^2 * billPath budget m t.1)

theorem exponential (hn : 3 ≤ n) (m : ℕ) (x : State n) (v : Fin n) {r : ℝ} (hr : |r| ≤ 1) :
    history m x (expo r m x v) ≤ 1 := by
  induction m generalizing x with
  | zero =>
    change exp (r * (load v x - load v x) - r^2 * 0) ≤ 1
    simp
  | succ k ih =>
    rw [history_succ]
    refine le_trans ((jobs n).mono fun i => ?_) (one_exp hn k x v hr)
    have he (t : History n) : expo r (k+1) x v (x :: t.1,t.2) =
        exp (r * jump k x v i - r^2 * budget k x) * expo r k (update x i) v t := by
      simp only [expo, dev_step k x v _ i, billPath, ← exp_add]
      congr 1
      ring
    simp only [he,Avg.scale]
    exact mul_le_of_le_one_right (exp_pos _).le (ih _)

end
end RingGap
