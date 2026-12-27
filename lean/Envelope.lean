import Empirical
import Mathlib.Analysis.Normed.Group.Tannery

namespace RingGap
noncomputable section
open Finset Filter Topology
variable {n : ℕ} [NeZero n] {B : ℝ} {f g : State n → ℝ} {φ : ℕ → ℕ}

theorem empirical_limit (h : Test B f) (hφ : StrictMono φ)
    (ht : ∀ x, Tendsto (fun k => empirical (φ k) f x) atTop (𝓝 (g x))) :
    Test B g ∧ ∀ x, g x ≤ P g x := by
  constructor
  · refine ⟨fun x => ge_of_tendsto' (ht x) fun k => (empirical_test h _).pos _,
      fun x => le_of_tendsto' (ht x) fun k => (empirical_test h _).bound _,?_⟩
    intro x c
    apply tendsto_nhds_unique (ht _)
    simp only [(empirical_test h _).shifts]
    exact ht x
  · intro x
    have hu : Tendsto (fun k => empirical (φ k) (P f) x) atTop (𝓝 (P g x)) := by
      simp only [empirical_P]
      unfold P
      exact (tendsto_finsetSum univ (fun i _ => ht (update x i))).div_const _
    exact (sub_eq_zero.mp (tendsto_nhds_unique (hu.sub (ht x)) (diff_zero hφ h x))).symm.le

theorem shared_limit {μ : Weights (State n)} (s : Invariant μ) (h : Test B f)
    (hφ : StrictMono φ) (ht : ∀ x, Tendsto (fun k => empirical (φ k) f x) atTop (𝓝 (g x))) :
    μ.mean f = g 0 := by
  obtain ⟨hg,hu⟩ := empirical_limit h hφ ht
  have hl : Tendsto (fun k => μ.mean (empirical (φ k) f)) atTop (𝓝 (μ.mean g)) := by
    refine tendsto_tsum_of_dominated_convergence (μ.total.mul_right B).summable
      (fun x => tendsto_const_nhds.mul (ht x)) (Eventually.of_forall ?_)
    intro k x
    have hv := empirical_test h (φ k)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (μ.pos x) (hv.pos x))]
    exact mul_le_mul_of_nonneg_left (hv.bound x) (μ.pos x)
  have he : μ.mean g = g 0 := by
    have hh (x) : μ.w x * g x = μ.w x * g 0 := by
      rcases (μ.pos x).eq_or_lt with hx|hx
      · rw [← hx,zero_mul,zero_mul]
      · rw [stationary_constant s hg hu hx]
    unfold Weights.mean
    simp only [hh]
    exact (μ.total.mul_right _).tsum_eq.trans (one_mul _)
  have hs (k : ℕ) : μ.mean (empirical k f) = μ.mean f := by
    have hh (x : State n) : μ.w x * empirical k f x =
        (∑ j ∈ range (k+1), μ.w x * P^[j] f x) * (((k+1:ℕ):ℝ)⁻¹) := by
      rw [empirical_eq,← mul_sum,div_eq_mul_inv,← mul_assoc]
      simp only [chain_eq]
    unfold Weights.mean
    simp only [hh]
    rw [tsum_mul_right,Summable.tsum_finsetSum (fun i _ =>
      μ.sums (h.iter i).pos (h.iter i).bound)]
    change (∑ j ∈ range (k+1), μ.mean (P^[j] f)) * _ = μ.mean f
    simp only [s.iter h,sum_const,card_range,nsmul_eq_mul]
    field_simp
  simp only [hs] at hl
  exact (tendsto_nhds_unique tendsto_const_nhds hl).trans he

theorem common_envelope (h : Test B f) :
    ∃ a, (∀ μ : Weights (State n), Invariant μ → μ.mean f = a) ∧
      ∀ U : ℝ, (∀ k : ℕ, P^[k] f 0 ≤ U) → a ≤ U := by
  obtain ⟨g,φ,hφ,ht⟩ := subsequence (B := B) (fun k => empirical k f)
    (fun k x => ⟨(empirical_test h k).pos x,(empirical_test h k).bound x⟩)
  refine ⟨g 0,fun μ s => shared_limit s h hφ ht,?_⟩
  intro U hu
  exact le_of_tendsto' (ht 0) fun k => Avg.le _ fun j => by rw [chain_eq]; exact hu j

end
end RingGap
