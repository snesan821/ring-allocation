import JointDecay

namespace RingGap.Sharp
noncomputable section
open Finset
def invSquare (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2

theorem inv_pos (j : ℕ) : 0 < invSquare j := by unfold invSquare; positivity

theorem square_sum (m : ℕ) : ∑ i ∈ range m, invSquare i ≤ 2 := by
  have h : ∑ i ∈ range m, invSquare i + 2/((m:ℝ)+1) ≤ 2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have he : invSquare m + 2/((m:ℝ)+1+1) ≤ 2/((m:ℝ)+1) := by
        unfold invSquare
        field_simp
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      linarith only [ih,he]
  exact (le_add_of_nonneg_right (by positivity)).trans h

theorem distance_sum (b m : ℕ) : ∑ i ∈ range m, invSquare (distance b i) ≤ 4 := by
  have aux (S : Finset ℕ) (hi : Set.InjOn (distance b) S) :
      ∑ i ∈ S, invSquare (distance b i) ≤ 2 := by
    rw [← sum_image hi]
    refine le_trans ?_ (square_sum ((S.image (distance b)).sup id + 1))
    exact sum_le_sum_of_subset_of_nonneg
      (fun i h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h)))
      (fun i _ _ => (inv_pos i).le)
  have hl : Set.InjOn (distance b) (↑((range m).filter (· ≤ b))) := by
    simp only [Set.InjOn,mem_coe,mem_filter,distance]
    intro i hi j hj e; omega
  have hr : Set.InjOn (distance b) (↑((range m).filter (fun i => ¬ i ≤ b))) := by
    simp only [Set.InjOn,mem_coe,mem_filter,distance]
    intro i hi j hj e; omega
  rw [← sum_filter_add_sum_filter_not _ (· ≤ b)]
  linarith only [aux _ hl,aux _ hr]

theorem weight_split (j d : ℕ) : ((j:ℝ)+1)^8*((d:ℝ)+1)^2 ≤ weight (max j d) := by
  unfold weight
  rw [show 10 = 8+2 from rfl,pow_add]
  gcongr <;> simp

theorem weighted_sum (b j m : ℕ) {F : ℕ → ℝ} {U : ℝ} (hu : 0 ≤ U)
    (hf : ∀ i, 0 ≤ F i) (hh : ∀ i < m, weight (max j (distance b i))*F i ≤ U) :
    ((j:ℝ)+1)^8 * ∑ i ∈ range m, F i ≤ 4*U := by
  have he (i) (hi : i ∈ range m) : ((j:ℝ)+1)^8 * F i ≤ invSquare (distance b i)*U := by
    rw [invSquare,one_div,le_inv_mul_iff₀ (by positivity)]
    linarith only [hh i (mem_range.mp hi),mul_le_mul_of_nonneg_right
      (weight_split j (distance b i)) (hf i)]
  have hh' := sum_le_sum he
  rw [← mul_sum,← sum_mul] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right (distance_sum _ _) hu)

end
end RingGap.Sharp
