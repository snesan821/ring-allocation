import Clock

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem passes_zero {f : State n → ℝ} (hp : ∀ x, 0 ≤ f x) (x : State n)
    (hz : ∀ k, chain k x f = 0) (i : Mark n) (k : ℕ) :
    chain k (update x i) f = 0 := by
  have he := hz (k+1)
  rw [chain_succ,jobs_sum,div_eq_zero_iff] at he
  have hn := NeZero.pos n
  have hs := he.resolve_right (by positivity)
  have ht (j : Mark n) : 0 ≤ chain k (update x j) f := Avg.ge _ hp
  exact le_antisymm ((single_le_sum (fun j _ => ht j) (mem_univ i)).trans_eq hs) (ht i)

theorem reach_flat {f : State n → ℝ} (hp : ∀ x, 0 ≤ f x) (x : State n)
    (hz : ∀ k, chain k x f = 0) (c : ℤ) (hc : ∀ i, x i ≤ c) :
    f (fun _ => c) = 0 := by
  suffices ∀ d : ℕ, ∀ y : State n, (∀ i, y i ≤ c) → (∑ i, (c-y i)) ≤ (d:ℤ) →
      (∀ k, chain k y f = 0) → f (fun _ => c) = 0 from
    this (∑ i, (c-x i)).toNat x hc (Int.self_le_toNat _) hz
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro y hy hd hz'
    by_cases h : ∀ i, y i = c
    · rw [← show y = fun _ => c from funext h]
      exact hz' 0
    push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,_,he⟩ := exists_mem_eq_inf' univ_nonempty y
    have hl (v : Fin n) : y i ≤ y v := he.symm.le.trans (inf'_le _ (mem_univ v))
    have hi : y i < c := (hl j).trans_lt ((hy j).lt_of_ne hj)
    have hk : pick y (i,false) = i := by
      have := hl (i+1)
      simp [pick,this.lt_or_eq]
    have hu : ∀ v, addJob y i v ≤ c := by
      intro v
      by_cases hv : v = i
      · subst v; simp [addJob]; omega
      · simpa [addJob,hv] using hy v
    have ht : ∑ v, (c - addJob y i v) = (∑ v, (c-y v)) - 1 := by
      simp [addJob,← sub_sub,sum_sub_distrib]
    have hn : 0 ≤ ∑ v, (c - addJob y i v) := sum_nonneg fun v _ => sub_nonneg.mpr (hu v)
    have hs := passes_zero hp y hz' (i,false)
    rw [update,hk] at hs
    exact ih (d-1) (by omega) _ hu (by omega) hs

end
end RingGap
