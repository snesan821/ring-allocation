import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

/-! The fixed-count, flat-start part of (A). Each call to P averages over
one uniform edge and one independent fair bit. Loads are never recentered. -/
namespace RingGap
noncomputable section

abbrev State (n : ℕ) := Fin n → ℤ
abbrev Mark (n : ℕ) := Fin n × Bool
variable {n : ℕ} [NeZero n]

def pick (x : State n) (a : Mark n) : Fin n :=
  let i := a.1
  let j := i + 1
  if x i < x j ∨ (x i = x j ∧ a.2 = false) then i else j

def addJob (x : State n) (i : Fin n) : State n :=
  fun v => x v + if v = i then 1 else 0

def P (f : State n → ℝ) (x : State n) : ℝ :=
  (∑ a : Mark n, f (addJob x (pick x a))) / (2 * n : ℝ)

def gap (x : State n) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty x : ℤ) -
  (Finset.univ.inf' Finset.univ_nonempty x : ℤ)

def NearRoot : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ k : ℕ,
    P^[k] gap (0 : State n) ≤ C * Real.sqrt n * (1 + Real.log n)^2

end
end RingGap
