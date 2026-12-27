import Average

/-! Okechukwu's tagged discrepancy, proved by summing over each old cell.
Only marks which selected the raised vertex can change their choice. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem unaffected (x : State n) (v : Fin n) (a : Mark n) (h : pick x a ≠ v) :
    pick (addJob x v) a = pick x a := by
  obtain ⟨a,_|_⟩ := a <;> simp [pick,addJob] at * <;>
    split_ifs at * <;> first | rfl | contradiction | omega

omit [NeZero n] in
theorem commute_job (x : State n) (i j : Fin n) :
    addJob (addJob x i) j = addJob (addJob x j) i := by
  funext v
  simp only [addJob]
  omega

def response (x : State n) (F : State n → ℝ) (i : Mark n) :=
  F (update x i) - F x

theorem uniform_cell (x : State n) (i : Mark n) (c : ℝ) (g : Row n)
    (h : ∀ j ∈ cell (pick x) (pick x i), g j = c) :
    proj (pick x) g i = c := by
  have hp := card_pos.mpr ⟨i, (mem_cell (pick x)).mpr rfl⟩
  rw [proj,mean, sum_congr rfl h, sum_const,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

theorem tag_step (x : State n) (F : State n → ℝ) (i : Mark n) :
    response x (P F) i =
      jobs n (fun b => proj (pick x) (response (update x b) F) i) := by
  rw [response,P_eq,P_eq,← Avg.sub,jobs_sum,jobs_sum]
  congr 1
  rw [← fiber_sum (pick x), ← fiber_sum (pick x)
    (fun b => proj (pick x) (response (update x b) F) i)]
  apply sum_congr rfl
  intro v _
  by_cases hv : v = pick x i
  · subst v
    have he (b) (hb : b ∈ cell (pick x) (pick x i)) : update x b = update x i := by
      rw [update,update,(mem_cell _).mp hb]
    calc
      _ = ∑ b ∈ cell (pick x) (pick x i), response (update x i) F b :=
        sum_congr rfl fun b hb => by rw [he b hb]; rfl
      _ = ∑ _b ∈ cell (pick x) (pick x i), proj (pick x) (response (update x i) F) i := by
        rw [sum_const,nsmul_eq_mul,cell_sum]; rfl
      _ = _ := sum_congr rfl fun b hb => by rw [he b hb]
  · refine sum_congr rfl fun b hb => ?_
    have h : pick x b ≠ pick x i := ((mem_cell _).mp hb).symm ▸ hv
    symm
    apply uniform_cell
    intro j hj
    have h' : pick x j ≠ pick x b := by rw [(mem_cell _).mp hj]; exact Ne.symm h
    simp only [response,update,unaffected x _ j h', unaffected x _ b h, (mem_cell _).mp hj]
    rw [commute_job]

def load (v : Fin n) (x : State n) : ℝ := x v

def tag (v : Fin n) (t : History n) (i : Mark n) :=
  ∑ j ∈ cell (pick t.2) v, pass t.1 (delta i) j

theorem tag_dual (v : Fin n) (t : History n) (i : Mark n) :
    tag v t i = pass t.1.reverse (fun j => if pick t.2 j = v then 1 else 0) i := by
  have h := pass_dual t.1 (delta i) (fun j => if pick t.2 j = v then 1 else 0)
  simpa [tag,cell,sum_filter,delta,ite_mul,mul_ite] using h

theorem tag_formula (k : ℕ) (x : State n) (v : Fin n) (i : Mark n) :
    response x (P^[k] (load v)) i = history k x (fun t => tag v t i) := by
  induction k generalizing x i with
  | zero =>
    change response x (load v) i = tag v ([],x) i
    rw [tag_dual]
    simp [response,load,update,addJob,pass,eq_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply',tag_step,history_succ]
    refine (jobs n).eq fun b => ?_
    simp only [proj,mean,ih,div_eq_mul_inv,tag_dual,List.reverse_cons,pass_append,pass]
    simp only [Avg.right,Avg.sum]

end
end RingGap
