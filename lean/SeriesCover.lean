import EdgeDecay
import SlopeTarget

namespace RingGap.Fit
noncomputable section
open Finset Real Filter Topology

theorem weighted_cover {α : Type} (μ : Weights α) (f : α → ℝ) (B : ℝ) (g : ℕ → α → ℝ)
    (a : ℕ → ℝ) (hp : ∀ x, 0 ≤ f x) (hb : 0 ≤ B) (hg : ∀ j x, 0 ≤ g j x)
    (cover : ∀ x, ∃ j, f x ≤ B + g j x) (hs : ∀ j, Summable (fun x => μ.w x * g j x))
    (ha : ∀ j, μ.mean (g j) ≤ a j) (hu : Summable a) :
    ∃ u ≤ B + ∑' j, a j, HasSum (fun x => μ.w x * f x) u := by
  classical
  choose v hv using cover
  have ht (j x) := mul_nonneg (μ.pos x) (hg j x)
  have hh (S : Finset α) : ∑ x ∈ S, μ.w x * f x ≤ B + ∑' j, a j := by
    let T := S.image v
    have hi (x : α) (hx : x ∈ S) :
        μ.w x * f x ≤ μ.w x * B + ∑ j ∈ T, μ.w x * g j x := by
      rw [← Finset.mul_sum,← mul_add]
      exact mul_le_mul_of_nonneg_left ((hv x).trans (add_le_add le_rfl
        (single_le_sum (fun j _ => hg j x) (mem_image_of_mem v hx)))) (μ.pos x)
    refine (sum_le_sum hi).trans ?_
    rw [sum_add_distrib,sum_comm (s := S) (t := T)]
    apply add_le_add
    · have h := (μ.total.mul_right B)
      exact (h.summable.sum_le_tsum _ (fun x _ => mul_nonneg (μ.pos x) hb)).trans
        (by rw [h.tsum_eq,one_mul])
    refine le_trans (sum_le_sum fun j _ => ((hs j).sum_le_tsum _ (fun x _ => ht j x)).trans
      (ha j)) ?_
    exact hu.sum_le_tsum _ fun j _ => (tsum_nonneg (ht j)).trans (ha j)
  have h : 0 ≤ fun x => μ.w x * f x := fun x => mul_nonneg (μ.pos x) (hp x)
  exact ⟨_,Real.tsum_le_of_sum_le h hh,(summable_of_sum_le h hh).hasSum⟩

theorem choose_gain : ∃ d : ℝ, 0 < d ∧ ratio^d * decay < 1 := by
  have hp : 0 < ratio := zero_lt_one.trans ratio_gt
  have hc : Continuous (fun d : ℝ => ratio^d * decay) := by
    simp_rw [Real.rpow_def_of_pos hp]
    exact (continuous_const.mul continuous_id).rexp.mul continuous_const
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), ratio^d * decay < 1 :=
    (hc.continuousWithinAt (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using decay_bounds.2))
  exact (Eventually.and (eventually_mem_nhdsWithin) hl).exists

theorem geo_price {r : ℝ} (hp : 0 ≤ r) (hr : r < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^2 * r^j) := by
  have he : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hp]
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 2 he).add
    (summable_geometric_of_norm_lt_one he)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hs
  linarith only [mul_nonneg (sq_nonneg ((j:ℝ)-1)) (pow_nonneg hp j)]

end
end RingGap.Fit
