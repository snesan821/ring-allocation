import Envelope

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {μ : Weights (State n)}

theorem unique_observations {ν : Weights (State n)} (s : Invariant μ) (t : Invariant ν)
    {B : ℝ} {f : State n → ℝ} (h : Test B f) : μ.mean f = ν.mean f := by
  obtain ⟨_,he,_⟩ := common_envelope h
  exact (he μ s).trans (he ν t).symm

theorem gap_shift (x : State n) (c : ℤ) : gap (shift x c) = gap x := by
  have hx (i j) : load i (shift x c) - load j (shift x c) = load i x - load j x := by
    simp [load,shift]
  obtain ⟨i,j,h1⟩ := gap_pair (shift x c)
  obtain ⟨u,v,h2⟩ := gap_pair x
  rw [hx] at h1
  have hv := pair_le_gap (shift x c) u v
  rw [hx] at hv
  exact le_antisymm (h1.trans_le (pair_le_gap x _ _)) (h2.trans_le hv)

theorem stationary_bound (s : Invariant μ) (f : State n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hs : ∀ x c, f (shift x c) = f x) {U : ℝ}
    (hu : ∀ k : ℕ, P^[k] f (0 : State n) ≤ U) :
    ∃ a ≤ U, HasSum (fun x => μ.w x * f x) a := by
  have hp : 0 ≤ fun x => μ.w x * f x := fun x => mul_nonneg (μ.pos x) (hf _)
  have hb (t : Finset (State n)) : ∑ x ∈ t, μ.w x * f x ≤ U := by
    let K := ∑ x ∈ t, f x
    let g (x : State n) := min (f x) K
    have hk : 0 ≤ K := sum_nonneg fun _ _ => hf _
    have h : Test K g := ⟨fun x => le_min (hf _) hk,fun x => min_le_right _ _,
      fun x c => congrArg (fun z => min z K) (hs x c)⟩
    have ht : ∑ x ∈ t, μ.w x * f x ≤ μ.mean g := by
      have he (x) (hx : x ∈ t) : g x = f x :=
        min_eq_left (single_le_sum (fun i _ => hf i) hx)
      rw [← sum_congr (s₁ := t) (s₂ := t) (f := fun x => μ.w x * g x)
        rfl (fun x hx => congrArg (μ.w x * ·) (he x hx))]
      exact (μ.sums h.pos h.bound).sum_le_tsum _ (fun x _ => mul_nonneg (μ.pos x) (h.pos x))
    obtain ⟨a,he,hl⟩ := common_envelope h
    refine ht.trans ((he μ s).trans_le (hl U ?_))
    intro j
    refine le_trans ?_ (hu j)
    rw [← chain_eq,← chain_eq]
    exact Avg.mono _ fun x => min_le_left _ _
  exact ⟨_,Real.tsum_le_of_sum_le hp hb,(summable_of_sum_le hp hb).hasSum⟩

end
end RingGap
