import Statement

namespace RingGap
noncomputable section
open Finset


/-- Probability weights on a discrete space. -/
structure Weights (α : Type) where
  w : α → ℝ
  pos : ∀ i, 0 ≤ w i
  total : HasSum w 1

def Weights.mean {α : Type} (μ : Weights α) (f : α → ℝ) := ∑' x, μ.w x * f x

def poisson (s : ℝ) (k : ℕ) := Real.exp (-s) * (s ^ k / k.factorial)

variable {n : ℕ} [NeZero n]

/-- The test functions see states modulo common integer shifts. Thus
the law can use any representatives of the normalized profiles. -/
structure Test (B : ℝ) (f : State n → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ B
  shifts : ∀ x c, f (fun i => x i + c) = f x

def Invariant (μ : Weights (State n)) :=
  ∀ (B : ℝ) (f : State n → ℝ), Test B f → μ.mean (P f) = μ.mean f

def ClockInvariant (μ : Weights (State n)) :=
  ∀ (B : ℝ) (f : State n → ℝ), Test B f → ∀ t : ℝ, 0 ≤ t →
    ∑' k, poisson (n*t) k * μ.mean (P^[k] f) = μ.mean f

def BoundA : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    let U := C * Real.sqrt n * (1 + Real.log n)^2
    (∀ k : ℕ, P^[k] gap (0 : State n) ≤ U) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ a ≤ U, HasSum (fun k => poisson (n*t) k * P^[k] gap (0 : State n)) a) ∧
    (∀ μ : Weights (State n), Invariant μ ∨ ClockInvariant μ →
      ∃ a ≤ U, HasSum (fun x => μ.w x * gap x) a)

end
end RingGap
