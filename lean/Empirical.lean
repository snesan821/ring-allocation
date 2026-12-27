import Harmonic

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open Filter Topology
variable {B : ℝ} {f : State n → ℝ}

theorem subsequence {α : Type} [Countable α] (u : ℕ → α → ℝ)
    (h : ∀ k x, 0 ≤ u k x ∧ u k x ≤ B) :
    ∃ g : α → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun k => u (φ k) x) atTop (𝓝 (g x)) := by
  have hc : IsCompact {x : α → ℝ | ∀ i, x i ∈ Set.Icc (0:ℝ) B} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨g,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := u) h
  exact ⟨g,φ,hφ,tendsto_pi_nhds.mp ht⟩

def empirical (k : ℕ) (f : State n → ℝ) (x : State n) :=
  (times (k+1)) (fun j => chain j x f)

theorem empirical_eq (k : ℕ) (f : State n → ℝ) (x : State n) :
    empirical k f x = (∑ j ∈ range (k+1), chain j x f) / (k+1:ℕ) := rfl

theorem empirical_test (h : Test B f) (k : ℕ) : Test B (empirical k f) := by
  constructor
  · intro x
    exact Avg.ge _ fun j => (chain j x).ge h.pos
  · intro x
    exact Avg.le _ fun j => (chain j x).le h.bound
  · intro x c
    unfold empirical
    exact Avg.eq _ fun j => by rw [chain_eq,chain_eq,(h.iter j).shifts]

theorem empirical_P (k : ℕ) (f : State n → ℝ) (x : State n) :
    empirical k (P f) x = P (empirical k f) x := by
  rw [P_eq,empirical_eq]
  simp only [empirical_eq,div_eq_mul_inv,Avg.right,Avg.sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← chain_succ,chain_eq,chain_eq,Function.iterate_succ_apply]

theorem empirical_diff (k : ℕ) (h : Test B f) (x : State n) :
    |empirical k (P f) x - empirical k f x| ≤ B / (k+1:ℕ) := by
  have he (j) : chain j x (P f) = chain (j+1) x f := by
    rw [chain_eq,chain_eq,Function.iterate_succ_apply]
  have hs := sum_range_succ' (fun j => chain j x f) (k+1)
  rw [sum_range_succ] at hs
  rw [empirical_eq,empirical_eq,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k+1))]
  simp only [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h0 : chain 0 x f = f x := rfl
  rw [abs_le]
  constructor <;> linarith only [hs,h0,h.pos x,h.bound x,(chain (k+1) x).ge h.pos,
    (chain (k+1) x).le h.bound]

theorem diff_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : Test B f) (x : State n) :
    Tendsto (fun k => empirical (φ k) (P f) x - empirical (φ k) f x) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => B / (φ k + 1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (neg_zero (G := ℝ) ▸ ht.neg) ht
    (fun k => (abs_le.mp (empirical_diff _ h x)).1)
    (fun k => (abs_le.mp (empirical_diff _ h x)).2)

end
end RingGap
