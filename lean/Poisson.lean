import Weights

namespace RingGap
noncomputable section
open Finset
open Real

theorem exp_series (s : ℝ) (hs : 0 ≤ s) :
    HasSum (fun k : ℕ => s ^ k / k.factorial) (exp s) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity),Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := CauSeq.equiv_lim (Complex.exp' s) ε hε
  refine ⟨N,fun j hj => ?_⟩
  rw [dist_eq_norm,← Complex.norm_real]
  push_cast
  rw [Complex.exp]
  exact hN j hj

def poissonLaw (s : ℝ) (hs : 0 ≤ s) : Weights ℕ where
  w := poisson s
  pos k := by unfold poisson; positivity
  total := by
    have h := (exp_series s hs).mul_left (exp (-s))
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    exact h

theorem poisson_bound (s : ℝ) (hs : 0 ≤ s) {g : ℕ → ℝ} {B : ℝ}
    (hn : ∀ k, 0 ≤ g k) (hb : ∀ k, g k ≤ B) :
    ∃ a ≤ B, HasSum (fun k => poisson s k * g k) a :=
  ⟨_,((poissonLaw s hs).mean_bounds hn hb).2,((poissonLaw s hs).sums hn hb).hasSum⟩

theorem poisson_first {g : ℕ → ℝ} {B : ℝ} (hn : ∀ k, 0 ≤ g k) (hb : ∀ k, g k ≤ B)
    (hc : ∀ s : ℝ, 0 ≤ s → ∑' k, poisson s k * g k = g 0) : g 1 ≤ g 0 := by
  have hh (s : ℝ) (hs : 0 < s) (hu : s ≤ 1) : g 1 ≤ g 0 + s * g 0 := by
    have h := ((poissonLaw s hs.le).sums hn hb).sum_le_tsum ({0,1} : Finset ℕ)
      (fun k _ => mul_nonneg ((poissonLaw s hs.le).pos k) (hn k))
    change ∑ k ∈ ({0,1} : Finset ℕ), poisson s k * g k ≤ ∑' k, poisson s k * g k at h
    rw [hc _ hs.le] at h
    simp [poisson] at h
    have hl : g 0 + s*g 1 ≤ exp s * g 0 := by
      rw [← inv_mul_le_iff₀ (exp_pos s),← exp_neg]
      linarith only [h]
    have ht := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |s| ≤ 1 by rwa [abs_of_pos hs]))).2
    apply le_of_mul_le_mul_left _ hs
    linarith only [hl,mul_le_mul_of_nonneg_right ht (hn 0)]
  by_contra! ht
  have hp : 0 < g 0 + 1 := by linarith only [hn 0]
  let s := min 1 ((g 1 - g 0)/(g 0+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (sub_pos.mpr ht) hp)
  have hr : s*(g 0+1) ≤ g 1 - g 0 := (le_div_iff₀ hp).mp (min_le_right _ _)
  linarith only [hh s hs (min_le_left _ _),hs,hr]

end
end RingGap
