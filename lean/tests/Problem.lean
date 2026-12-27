import Exact

/- A consumer of Exact alone. Write the observable, the Poisson weights and
   the six bounds here so that a successful build also tests their types. -/
open RingGap
noncomputable section

private def rangeOf {n : ℕ} [NeZero n] (x : Fin n → ℤ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty x : ℤ) -
  (Finset.univ.inf' Finset.univ_nonempty x : ℤ)

private def three {n : ℕ} [NeZero n] (f : State n → ℝ) (u : ℝ) : Prop :=
  (∀ k : ℕ, P^[k] f (0 : State n) ≤ u) ∧
  (∀ t : ℝ, 0 ≤ t → ∃ a ≤ u, HasSum
    (fun k : ℕ => (Real.exp (-(n*t)) * ((n*t)^k / k.factorial)) * P^[k] f (0 : State n)) a) ∧
  (∀ μ : Weights (State n), Invariant μ ∨ ClockInvariant μ →
    ∃ a ≤ u, HasSum (fun x => μ.w x * f x) a)

example : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    three (n := n) (fun x => rangeOf x ^ 2) (C * n) ∧
    three (n := n) rangeOf (D * Real.sqrt n) := by
  obtain ⟨⟨C, hC, sq⟩, ⟨D, hD, first⟩⟩ := ringExact
  exact ⟨C, D, hC, hD, fun n _ hn => ⟨sq n hn, first n hn⟩⟩

example (n : ℕ) [NeZero n] :
    ∃! μ : Weights (State n), Normalized μ ∧ (Invariant μ ∨ ClockInvariant μ) :=
  equilibrium n
