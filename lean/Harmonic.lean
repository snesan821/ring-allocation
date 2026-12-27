import Reach

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {B : ℝ} {f : State n → ℝ} {μ : Weights (State n)}

theorem sub_iter (hu : ∀ x, f x ≤ P f x) (k : ℕ) (x : State n) :
    f x ≤ P^[k] f x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,← chain_eq]
    rw [← chain_eq] at ih
    exact ih.trans ((chain k x).mono hu)

theorem stationary_constant (s : Invariant μ) (h : Test B f) (hu : ∀ x, f x ≤ P f x)
    {x : State n} (hx : 0 < μ.w x) : f x = f 0 := by
  let g (y : State n) := (f y - f x)^2
  have hz (k : ℕ) : chain k x g = 0 := by
    have he := μ.mean_eq h.pos (h.iter k).bound (sub_iter hu k) (s.iter h k) hx
    have hq (y : State n) : (f y)^2 ≤ P^[k] (fun z => (f z)^2) y := by
      have ht := (chain k y).sq f
      rw [chain_eq,chain_eq] at ht
      exact (pow_le_pow_left₀ (h.pos y) (sub_iter hu k y) 2).trans ht
    have he' := μ.mean_eq h.square.pos (h.square.iter k).bound hq (s.iter h.square k) hx
    unfold g
    simp only [sub_sq,Avg.add,Avg.sub,Avg.const,Avg.right,Avg.scale]
    rw [chain_eq,chain_eq,he,he']
    ring
  let c := univ.sup' univ_nonempty x
  have ht := reach_flat (f := g) (fun _ => sq_nonneg _) x hz c
    (fun i => le_sup' _ (mem_univ i))
  have he : f (fun _ => c) = f 0 := by simpa using h.shifts 0 c
  unfold g at ht
  rw [he] at ht
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ht)).symm

end
end RingGap
