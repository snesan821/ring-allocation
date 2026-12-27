import Mathlib.Analysis.SpecialFunctions.Pow.Real
import StatementA
namespace RingGap
noncomputable section

/-- A gain over the second moment on a stationary edge. -/
def SlopeGain : Prop :=
  ∃ p C : ℝ, 2 < p ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ μ : Weights (State n), Invariant μ → ∀ i : Fin n,
      ∃ a ≤ C, HasSum (fun x => μ.w x * |(x i : ℝ) - x (i+1)| ^ p) a
end
end RingGap
