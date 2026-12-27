import Boxes

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open Filter Topology
variable {w : State n → ℝ} {φ : ℕ → ℕ}

def Cluster (w : State n → ℝ) (φ : ℕ → ℕ) :=
  ∀ x, Tendsto (fun k => frequency (φ k) x) atTop (𝓝 (w x))

theorem Cluster.finite (h : Cluster w φ) (t : Finset (State n)) (f : State n → ℝ) :
    Tendsto (fun k => ∑ y ∈ t, frequency (φ k) y * f y) atTop (𝓝 (∑ y ∈ t, w y * f y)) :=
  tendsto_finsetSum t fun i _ => (h i).mul_const _

theorem Cluster.pos (h : Cluster w φ) (x : State n) : 0 ≤ w x :=
  ge_of_tendsto' (h x) fun k => (empirical_test (atom_test x) (φ k)).pos _

theorem Cluster.total (h : Cluster w φ) : HasSum w 1 := by
  have ht : Test 1 (fun _ : State n => 1) := ⟨fun _ => zero_le_one,fun _ => le_rfl,fun _ _ => rfl⟩
  have hc (k : ℕ) : empirical k (fun _ : State n => 1) 0 = 1 := by
    simp only [empirical,Avg.const]
  have hs (t : Finset (State n)) : ∑ x ∈ t, w x ≤ 1 := by
    have hh := h.finite t (fun _ => 1)
    simp only [mul_one] at hh
    apply le_of_tendsto' hh
    intro k
    simpa only [hc,mul_one] using frequency_le (φ k) t ht
  have hu := summable_of_sum_le h.pos hs
  have he : ∑' x, w x = 1 := by
    refine le_antisymm (Real.tsum_le_of_sum_le h.pos hs) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨t,hb⟩ := tight ht hε
    have hh : 1 ≤ (∑ y ∈ t, w y * 1) + ε := ge_of_tendsto' ((h.finite t (fun _ => 1)).add_const ε)
      (fun k => (hc (φ k)).symm.trans_le (hb (φ k)))
    simp only [mul_one] at hh
    exact hh.trans (add_le_add (hu.sum_le_tsum _ fun x _ => h.pos x) le_rfl)
  exact he ▸ hu.hasSum

theorem compare_limits {μ : Weights (State n)} (h : Cluster μ.w φ) {B : ℝ} {f g : State n → ℝ}
    (hf : Test B f) (hg : Test B g)
    (hd : Tendsto (fun k => empirical (φ k) f 0 - empirical (φ k) g 0) atTop (𝓝 0)) :
    μ.mean f ≤ μ.mean g := by
  refine (μ.sums hf.pos hf.bound).tsum_le_of_sum_le fun t => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u,hu⟩ := tight hg hε
  have ht (k : ℕ) :
      ∑ y ∈ t, frequency (φ k) y * f y ≤
      (∑ y ∈ u, frequency (φ k) y * g y) + ε +
        (empirical (φ k) f 0 - empirical (φ k) g 0) := by
    linarith only [frequency_le (φ k) t hf,hu (φ k)]
  have hs := le_of_tendsto_of_tendsto' (h.finite t f) (((h.finite u g).add_const ε).add hd) ht
  rw [add_zero] at hs
  exact hs.trans (add_le_add ((μ.sums hg.pos hg.bound).sum_le_tsum u
    (fun x _ => mul_nonneg (μ.pos x) (hg.pos x))) le_rfl)

theorem limit_invariant {μ : Weights (State n)} (h : Cluster μ.w φ) (hφ : StrictMono φ) :
    Invariant μ := by
  intro B f hf
  have ht := diff_zero hφ hf 0
  refine le_antisymm (compare_limits h hf.step hf ht) (compare_limits h hf hf.step ?_)
  simpa only [neg_sub,neg_zero] using ht.neg

end
end RingGap
