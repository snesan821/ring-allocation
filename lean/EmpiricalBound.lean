import RootTransfer

/-! Transfer eventual inequalities for finite averages to unbounded
nonnegative observables. No mixing, interchange of two limits or rate. -/
namespace RingGap
noncomputable section
open Finset Filter Topology

variable {n : ℕ} [NeZero n] {μ : Weights (State n)} {U B : ℝ}
    {f : State n → ℝ}

theorem empirical_tendsto (s : Invariant μ) (hf : Test B f) :
    Tendsto (fun k => start (k+1) n f) atTop (𝓝 (μ.mean f)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,_,hv⟩ := strictMono_subseq_of_tendsto_atTop hu
  obtain ⟨g,φ,hφ,ht⟩ := subsequence (B := B) (fun k => empirical (u (v k)) f)
    (fun k x => ⟨(empirical_test hf _).pos x,(empirical_test hf _).bound x⟩)
  rw [shared_limit s hf (hv.comp hφ) ht]
  exact ⟨v ∘ φ,ht 0⟩

theorem empirical_bound (s : Invariant μ) (hf : Test B f)
    (hu : ∀ᶠ k in atTop, empirical k f 0 ≤ U) : μ.mean f ≤ U :=
  le_of_tendsto (empirical_tendsto s hf) hu

theorem empirical_unbounded (s : Invariant μ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ x c, f (shift x c) = f x)
    (hu : ∀ᶠ k in atTop, empirical k f 0 ≤ U) :
    ∃ a ≤ U, HasSum (fun x => μ.w x * f x) a := by
  have hp : 0 ≤ fun x => μ.w x * f x := fun x => mul_nonneg (μ.pos x) (hf _)
  have hb (t : Finset (State n)) : ∑ x ∈ t, μ.w x * f x ≤ U := by
    let K := ∑ x ∈ t, f x
    let g (x : State n) := min (f x) K
    have hk : 0 ≤ K := sum_nonneg fun _ _ => hf _
    have h : Test K g := ⟨fun x => le_min (hf _) hk,fun x => min_le_right _ _,
      fun x c => congrArg (fun z => min z K) (hs x c)⟩
    have he (x) (hx : x ∈ t) : g x = f x :=
      min_eq_left (single_le_sum (fun i _ => hf i) hx)
    rw [← sum_congr (s₁ := t) (s₂ := t) (f := fun x => μ.w x * g x)
      rfl (fun x hx => congrArg (μ.w x * ·) (he x hx))]
    refine ((μ.sums h.pos h.bound).sum_le_tsum _ (fun x _ =>
      mul_nonneg (μ.pos x) (h.pos x))).trans (empirical_bound s h ?_)
    filter_upwards [hu] with k hk'
    exact le_trans (show start (k+1) n g ≤ start (k+1) n f from
      Avg.mono _ fun x => min_le_left _ _) hk'
  exact ⟨_,Real.tsum_le_of_sum_le hp hb,(summable_of_sum_le hp hb).hasSum⟩

theorem eventually_long (n M : ℕ) : ∀ᶠ k in atTop, Long n (k+1) M := by
  obtain ⟨H,_,h,_⟩ := choose_length n M 0
  filter_upwards [eventually_ge_atTop H] with k hk
  have hh : (H:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
  exact ⟨by have := h.len; omega,h.debit.trans hh,h.edge.trans hh⟩

theorem invariant_fourth (s : Invariant μ) :
    ∃ a ≤ 10^10*(n:ℝ)^6, HasSum (fun x => μ.w x * gap2 x ^ 2) a := by
  refine empirical_unbounded s (fun _ => sq_nonneg _) (fun x c => ?_)
    (Eventually.of_forall fun k => ?_)
  · rw [gap2,gap2,gap_shift]
  · exact shifted_fourth (n := n) (H := k+1) (Nat.zero_le _)

end
end RingGap
