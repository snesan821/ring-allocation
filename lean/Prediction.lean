import Motion

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def noise (E : Avg (State n)) := sqM E - norm2 (avgVec E Z)

omit [NeZero n] in
theorem square_id {α : Type} (E : Avg α) (f : α → ℝ) (a : ℝ) :
    E (fun x => (f x-a)^2) = E (fun x => (f x)^2) - (E f)^2 + (E f-a)^2 := by
  simp only [sub_sq,Avg.add,Avg.sub,Avg.const,Avg.right,Avg.scale]
  ring

omit [NeZero n] in
theorem prediction (E : Avg (State n)) (u : Vec n) :
    E (fun y => norm2 (Z y - u)) = noise E + norm2 (avgVec E Z - u) := by
  simp only [norm2,noise,sqM,avgVec,Pi.sub_apply,Avg.sum]
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => square_id _ _ _

omit [NeZero n] in
theorem centered_le (u : Vec n) (a : ℝ) (h : ∑ i, u i = 0) :
    norm2 u ≤ ∑ i, (u i + a)^2 := by
  simp only [add_sq,sum_add_distrib,← sum_mul,← mul_sum,h,mul_zero,zero_mul,add_zero,norm2]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem noise_bound (m : ℕ) (x : State n) : noise (chain m x) ≤ ∑ i, mse m x i := by
  let E := chain m x
  have hzero : ∑ i, avgVec E Z i = 0 := by
    unfold avgVec
    rw [← Avg.sum]
    simp only [Z_zero,Avg.const]
  have h (y : State n) : norm2 (Z y - avgVec E Z) ≤ ∑ i, (dev m x i y)^2 := by
    apply le_trans (centered_le _ (mass y / n - E (fun z => mass z / n))
      (by simp only [Pi.sub_apply,sum_sub_distrib,Z_zero,hzero,sub_self]))
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    simp only [dev,Pi.sub_apply,avgVec,Z,Avg.sub,E]
    ring
  have hs := E.mono h
  rw [prediction,sub_self,Avg.sum] at hs
  exact (le_add_of_nonneg_right (norm2_pos _)).trans hs

theorem pred_avg {H : ℕ} [NeZero H] (k d : ℕ) (hk : k ≤ H) :
    start H n (fun x => norm2 (predict (k+d) x - predict k x)) ≤ 3*d := by
  have hp := NeZero.pos n
  have h := (start H n).mono (fun x => pred_change x k d)
  simp only [div_eq_mul_inv,Avg.scale,Avg.add,Avg.const,Avg.right] at h
  have hu := shifted_variation (n := n) hk
  rw [after_eq] at hu
  have ht := (div_le_iff₀ (show (0:ℝ) < n by positivity)).mpr
    (show start H n (fun x => chain k x variation) ≤ 2*n from hu)
  rw [div_eq_mul_inv] at ht
  linarith only [h,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg d)]

theorem pred_avg_abs {H : ℕ} [NeZero H] (k m : ℕ) (hm : m ≤ H) :
    start H n (fun x => norm2 (predict k x - predict m x)) ≤ 3*|(k:ℝ)-m| := by
  rcases le_total k m with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [norm2_swap (predict k _) (predict (k+d) _),Nat.cast_add,
      sub_add_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    exact pred_avg (H := H) (n := n) k d (by omega)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg d)]
    exact pred_avg m d hm

end
end RingGap
