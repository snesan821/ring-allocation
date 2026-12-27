import Tag

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def jump (k : ℕ) (x : State n) (v : Fin n) (i : Mark n) :=
  chain k (update x i) (load v) - chain (k+1) x (load v)

def centered (v : Fin n) (t : History n) (i : Mark n) :=
  ∑ j ∈ cell (pick t.2) v, (pass t.1 (delta i) j - flat n)

theorem jump_mean (k : ℕ) (x : State n) (v : Fin n) :
    jobs n (jump k x v) = 0 := by
  unfold jump
  rw [Avg.sub,Avg.const,chain_succ,sub_self]

theorem tag_unit (v : Fin n) (t : History n) (i : Mark n) :
    0 ≤ tag v t i ∧ tag v t i ≤ 1 := by
  have h := (law_delta i).pass t.1
  exact ⟨sum_nonneg fun j _ => h.pos j,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.pos j)).trans_eq h.mass⟩

theorem jump_tag (k : ℕ) (x : State n) (v : Fin n) (i : Mark n) :
    jump k x v i = history k x (fun t => tag v t i) -
      jobs n (fun j => history k x (fun t => tag v t j)) := by
  simp only [← tag_formula, response, Avg.sub, Avg.const, jump, chain_succ, chain_eq]
  ring

theorem jump_abs (k : ℕ) (x : State n) (v : Fin n) (i : Mark n) : |jump k x v i| ≤ 1 := by
  have h (j) : 0 ≤ history k x (fun t => tag v t j) ∧
      history k x (fun t => tag v t j) ≤ 1 :=
    ⟨Avg.ge _ fun t => (tag_unit v t j).1, Avg.le _ fun t => (tag_unit v t j).2⟩
  rw [jump_tag, abs_le]
  constructor <;> linarith [(h i).1,(h i).2,(jobs n).ge fun j => (h j).1,
    (jobs n).le fun j => (h j).2]

theorem tag_center (v : Fin n) (t : History n) (i : Mark n) :
    centered v t i = tag v t i - jobs n (tag v t) := by
  have h (j) : ∑ l, pass t.1 (delta l) j = 1 := columns _ _ (by simp [delta]) _
  rw [centered,sum_sub_distrib,jobs_sum]
  unfold tag
  congr 1
  rw [sum_comm]
  simp [h,flat,div_eq_mul_inv]

theorem jump_center (k : ℕ) (x : State n) (v : Fin n) (i : Mark n) :
    jump k x v i = history k x (fun t => centered v t i) := by
  rw [jump_tag]
  simp only [tag_center, jobs_sum, div_eq_mul_inv, Avg.sub, Avg.right, Avg.sum]

theorem collapse (hn : 3 ≤ n) (v : Fin n) (t : History n) (i : Mark n) :
    centered v t i ^ 2 ≤
      4 * ∑ j ∈ cell (pick t.2) v, (pass t.1 (delta i) j - flat n)^2 := by
  let f := fun j => pass t.1 (delta i) j - flat n
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (cell (pick t.2) v) (r := f)
    (f := fun _ => (1:ℝ)) (g := fun j => f j ^ 2)
    (by simp) (fun _ _ => sq_nonneg _) (by simp)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (four_marks hn t.2 v) (sum_nonneg fun _ _ => sq_nonneg _))

theorem collapse_col (hn : 3 ≤ n) (v : Fin n) (t : History n) :
    ∑ i, centered v t i ^ 2 ≤ 16 * worst t.1.reverse := by
  have h := sum_le_sum (s := univ) fun i _ => collapse hn v t i
  rw [← mul_sum,sum_comm] at h
  have h' := sum_le_sum (s := cell (pick t.2) v) fun j _ => column_bound hn t.1 j
  rw [sum_const,nsmul_eq_mul] at h'
  have hw : 0 ≤ worst t.1.reverse :=
    (sum_nonneg fun i _ => sq_nonneg _).trans (column_bound hn t.1 (0,false))
  linarith only [h,h',mul_le_mul_of_nonneg_right (four_marks hn t.2 v) hw]

theorem collapse_all (hn : 3 ≤ n) (t : History n) :
    ∑ v, ∑ i, centered v t i ^ 2 ≤ 4 * traceE t.1 := by
  rw [sum_comm]
  unfold traceE
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := sum_le_sum (s := univ) fun v _ => collapse hn v t i
  rw [← mul_sum, fiber_sum] at h
  exact h

def vari (k : ℕ) (x : State n) (v : Fin n) := jobs n (fun i => jump k x v i ^ 2)
def budget (k : ℕ) (x : State n) := 16 * history k x (fun t => worst t.1.reverse) / (2*n : ℝ)
def total (k : ℕ) (x : State n) := 4 * history k x (fun t => traceE t.1) / (2*n : ℝ)

theorem jump_sq (k : ℕ) (x : State n) (v : Fin n) :
    vari k x v ≤ history k x (fun t => ∑ i, centered v t i ^ 2) / (2*n : ℝ) := by
  rw [vari,jobs_sum,Avg.sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i _ => by rw [jump_center]; exact Avg.sq _ _

theorem common (hn : 3 ≤ n) (k : ℕ) (x : State n) (v : Fin n) : vari k x v ≤ budget k x := by
  refine (jump_sq k x v).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [← Avg.scale]
  exact Avg.mono _ (collapse_col hn v)

theorem all_vari (hn : 3 ≤ n) (k : ℕ) (x : State n) : ∑ v, vari k x v ≤ total k x := by
  have h := sum_le_sum (s := univ) fun v _ => jump_sq k x v
  unfold total
  simp only [div_eq_mul_inv, ← sum_mul, ← Avg.sum] at h
  rw [div_eq_mul_inv, ← Avg.scale]
  exact h.trans (mul_le_mul_of_nonneg_right (Avg.mono _ (collapse_all hn)) (by positivity))

end
end RingGap
