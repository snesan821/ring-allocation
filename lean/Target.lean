import StatementA

namespace RingGap
noncomputable section

/-- Both parts of Problem 9.1, with a bound at every fixed count as well. -/
def Root : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    let U := C * Real.sqrt n
    (∀ k : ℕ, P^[k] gap (0 : State n) ≤ U) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ a ≤ U, HasSum (fun k => poisson (n*t) k * P^[k] gap (0 : State n)) a) ∧
    (∀ μ : Weights (State n), Invariant μ ∨ ClockInvariant μ →
      ∃ a ≤ U, HasSum (fun x => μ.w x * gap x) a)

end
end RingGap
