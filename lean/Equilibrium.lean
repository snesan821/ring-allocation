import Cluster

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open Filter Topology

/-- Choose the unique representative in each class with zero at site zero. -/
def Normalized (μ : Weights (State n)) := ∀ x, x 0 ≠ 0 → μ.w x = 0

theorem rep_zero (x : State n) : representative x 0 = 0 := by simp [representative,shift]

theorem rep_fixed {x : State n} (hx : x 0 = 0) : representative x = x := by
  ext i
  simp [representative,shift,hx]

theorem normalized_mean {μ : Weights (State n)} (h : Normalized μ) (x : State n) :
    μ.mean (atom x) = μ.w x := by
  unfold Weights.mean
  rw [tsum_eq_single x]
  · by_cases hx : x 0 = 0
    · simp [atom,rep_fixed hx]
    · simp [h x hx]
  · intro y hy
    by_cases he : y 0 = 0
    · simp [atom,rep_fixed he,hy]
    · simp [h y he]

theorem exists_equilibrium (n : ℕ) [NeZero n] :
    ∃ μ : Weights (State n), Normalized μ ∧ Invariant μ := by
  have h (k : ℕ) (x : State n) : 0 ≤ frequency k x ∧ frequency k x ≤ 1 :=
    ⟨(empirical_test (atom_test x) k).pos 0,(empirical_test (atom_test x) k).bound 0⟩
  obtain ⟨w,φ,hφ,ht⟩ := subsequence _ h
  have hc : Cluster w φ := ht
  let μ : Weights (State n) := ⟨w,hc.pos,hc.total⟩
  refine ⟨μ,?_,limit_invariant hc hφ⟩
  intro x hx
  have he : atom x = fun _ => 0 := by
    ext y
    have hn : representative y ≠ x := fun e => hx (e ▸ rep_zero y)
    simp [atom,hn]
  have hg := ht x
  simp only [frequency,he,empirical,Avg.const] at hg
  exact tendsto_nhds_unique hg tendsto_const_nhds

theorem equilibrium (n : ℕ) [NeZero n] :
    ∃! μ : Weights (State n), Normalized μ ∧ (Invariant μ ∨ ClockInvariant μ) := by
  obtain ⟨μ,hm,hi⟩ := exists_equilibrium n
  refine ⟨μ,⟨hm,Or.inl hi⟩,?_⟩
  rintro ν ⟨hn,hj⟩
  have he : ν.w = μ.w := by
    funext x
    rw [← normalized_mean hn,← normalized_mean hm]
    exact unique_observations (hj.elim id clock_iff.mp) hi (atom_test x)
  cases μ
  cases ν
  congr

end
end RingGap
