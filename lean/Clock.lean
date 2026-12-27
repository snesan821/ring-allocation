import Poisson

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {μ : Weights (State n)} {B : ℝ} {f : State n → ℝ}

theorem ClockInvariant.step (s : ClockInvariant μ) (h : Test B f) :
    μ.mean (P f) ≤ μ.mean f := by
  let g (k : ℕ) := μ.mean (P^[k] f)
  have hb (k : ℕ) : 0 ≤ g k ∧ g k ≤ B :=
    μ.mean_bounds (h.iter k).pos (h.iter k).bound
  refine poisson_first (g := g) (fun k => (hb k).1) (fun k => (hb k).2) ?_
  intro a ha
  have hc := s _ _ h (a/n) (by positivity)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [show (n:ℝ)*(a/n) = a by field_simp] at hc
  exact hc

theorem clock_iff : ClockInvariant μ ↔ Invariant μ := by
  constructor
  · intro s B f h
    have hc : Test B (fun x => B - f x) :=
      ⟨fun x => sub_nonneg.mpr (h.bound x),fun x => sub_le_self _ (h.pos x),
       fun x c => by rw [h.shifts]⟩
    have ht := s.step hc
    have he : P (fun x => B - f x) = fun x => B - P f x := by
      funext x
      rw [P_eq,P_eq,Avg.sub,Avg.const]
    have sub {u : State n → ℝ} (hu : Test B u) :
        μ.mean (fun x => B - u x) = B - μ.mean u := by
      unfold Weights.mean
      simp only [mul_sub]
      rw [(μ.total.mul_right B).summable.tsum_sub (μ.sums hu.pos hu.bound),
        (μ.total.mul_right B).tsum_eq,one_mul]
    rw [he,sub h.step,sub h] at ht
    exact le_antisymm (s.step h) (by linarith)
  · intro s B f h t ht
    simp only [s.iter h]
    exact ((poissonLaw (n*t) (by positivity)).total.mul_right (μ.mean f)).tsum_eq.trans
      (one_mul _)

end
end RingGap
