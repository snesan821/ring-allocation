import Center

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem selected_diff (x y : State n) (i : Fin n) (b : Bool) :
    2 * (Z x (pick x (i,b)) - Z y (pick x (i,b))) ≤
      (Z x i - Z y i) + (Z x (i+1) - Z y (i+1)) + |slope i y| := by
  have h := picked x i b
  have h1 := le_abs_self (slope i y)
  have h2 := neg_le_abs (slope i y)
  have h3 := abs_nonneg (slope i x)
  unfold Z slope at *
  simp only [pick] at h ⊢
  split <;> split_ifs at h <;> first | contradiction | linarith

theorem movement (x y : State n) :
    jobs n (fun a => distance (update x a) y) ≤ distance x y + (1 + variation y/n) := by
  have hn := NeZero.pos n
  let g := Z x - Z y
  have hg : ∑ i, g i = 0 := by simp [g,sum_sub_distrib,Z_zero]
  have hg' : ∑ i, g (i+1) = 0 := (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g).trans hg
  have hs : (∑ a, 2 * g (pick x a)) ≤ 2 * variation y := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, 2 * (g i + g (i+1) + |slope i y|) := by
        refine sum_le_sum fun i _ => ?_
        rw [Fintype.sum_bool]
        simp only [g,Pi.sub_apply]
        linarith only [selected_diff x y i true, selected_diff x y i false]
      _ = _ := by rw [← mul_sum,sum_add_distrib,sum_add_distrib,hg,hg',zero_add,zero_add]; rfl
  have h : jobs n (fun a => 2 * g (pick x a)) ≤ variation y/n := by
    rw [jobs_sum,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  simp only [update,Z_shift]
  rw [Avg.add,Avg.const]
  simp only [g,Pi.sub_apply] at h
  linarith only [h,show 0 ≤ (1:ℝ)/n by positivity]

theorem motion (k : ℕ) (x y : State n) :
    chain k x (fun z => distance z y) ≤ distance x y + k * (1 + variation y/n) := by
  induction k generalizing x with
  | zero => rw [Nat.cast_zero,zero_mul,add_zero]; exact le_rfl
  | succ k ih =>
    rw [chain_succ,Nat.cast_succ]
    have h := (jobs n).mono fun a => ih (update x a)
    rw [Avg.add,Avg.const] at h
    linarith only [h,movement x y]

theorem shifted_variation {H : ℕ} [NeZero H] {j : ℕ} (h : j ≤ H) :
    after (start H n) j variation ≤ 2*n := by
  have hp := NeZero.pos H
  rw [after_eq,start_eq,div_le_iff₀ (by positivity)]
  let f := fun i => chain i (0 : State n) variation
  have h1 : ∑ i ∈ range (j+H), f i ≤ (j+H:ℕ)*((n:ℝ)-1) := by
    unfold f
    rw [initial_drift]
    exact sub_le_self _ (Avg.ge _ V_pos)
  rw [sum_range_add,Nat.cast_add] at h1
  have h2 : 0 ≤ ∑ i ∈ range j, f i :=
    sum_nonneg fun i _ => Avg.ge _ fun x => sum_nonneg fun _ _ => abs_nonneg _
  simp_rw [← compose,Nat.add_comm _ j]
  change ∑ i ∈ range H, f (j+i) ≤ _
  linarith only [h1,h2,mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ H by exact_mod_cast h) (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) H,Nat.cast_nonneg (α := ℝ) j]

def predict (k : ℕ) (x : State n) := avgVec (chain k x) Z

theorem pred_change (x : State n) (k d : ℕ) :
    norm2 (predict (k+d) x - predict k x) ≤
    d * (1 + chain k x variation/n) := by
  have he : predict (k+d) x - predict k x =
      avgVec (chain k x) (fun y => avgVec (chain d y) (fun z => Z z - Z y)) := by
    funext i
    simp only [predict,avgVec,Pi.sub_apply,Avg.sub,Avg.const,compose]
  rw [he]
  apply (norm2_jensen _ _).trans
  have hh (y : State n) :
      norm2 (avgVec (chain d y) (fun z => Z z - Z y)) ≤ d * (1 + variation y/n) := by
    have h := (norm2_jensen (chain d y) (fun z => Z z - Z y)).trans (motion d y y)
    simpa [distance,norm2] using h
  have hs := (chain k x).mono hh
  simp only [div_eq_mul_inv, Avg.scale,Avg.add,Avg.const,Avg.right] at hs ⊢
  exact hs

end
end RingGap
