import StatementA
import Theorem

namespace RingGap
noncomputable section
open Finset
variable {α : Type}

theorem Weights.sums (μ : Weights α) {f : α → ℝ} {B : ℝ}
    (hl : ∀ x, 0 ≤ f x) (hh : ∀ x, f x ≤ B) :
    Summable (fun x => μ.w x * f x) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (μ.pos x) (hl x))
    (fun x => mul_le_mul_of_nonneg_left (hh x) (μ.pos x)) (μ.total.mul_right B).summable

theorem Weights.mean_bounds (μ : Weights α) {f : α → ℝ} {B : ℝ}
    (hl : ∀ x, 0 ≤ f x) (hh : ∀ x, f x ≤ B) :
    0 ≤ μ.mean f ∧ μ.mean f ≤ B := by
  refine ⟨tsum_nonneg (fun x => mul_nonneg (μ.pos x) (hl x)),?_⟩
  have hu := μ.total.mul_right B
  refine ((μ.sums hl hh).tsum_le_tsum
    (fun x => mul_le_mul_of_nonneg_left (hh x) (μ.pos x)) hu.summable).trans ?_
  rw [hu.tsum_eq,one_mul]

theorem Weights.mean_eq (μ : Weights α) {f g : α → ℝ} {B : ℝ}
    (hl : ∀ x, 0 ≤ f x) (hh : ∀ x, g x ≤ B) (hle : ∀ x, f x ≤ g x)
    (he : μ.mean g = μ.mean f) {x : α} (hx : 0 < μ.w x) : g x = f x := by
  have hf := μ.sums hl (fun x => (hle x).trans (hh x))
  have hg := μ.sums (fun x => (hl x).trans (hle x)) hh
  have ht := (hg.sub hf).le_tsum x (fun y _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (hle y) (μ.pos y)))
  simp only [hg.tsum_sub hf] at ht
  unfold Weights.mean at he
  rw [he,sub_self] at ht
  exact le_antisymm (le_of_mul_le_mul_left (sub_nonpos.mp ht) hx) (hle x)

variable {n : ℕ} [NeZero n] {B : ℝ} {f : State n → ℝ}

theorem Test.step (h : Test B f) : Test B (P f) := by
  constructor
  · intro x
    rw [P_eq]
    exact (jobs n).ge fun _ => h.pos _
  · intro x
    rw [P_eq]
    exact (jobs n).le fun _ => h.bound _
  · intro x c
    change P f (shift x c) = _
    rw [P_eq,P_eq]
    exact Avg.eq _ fun i => by rw [update_shift]; exact h.shifts _ _

theorem Test.iter (h : Test B f) (k : ℕ) : Test B (P^[k] f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step

omit [NeZero n] in
theorem Test.square (h : Test B f) : Test (B^2) (fun x => f x ^ 2) :=
  ⟨fun _ => sq_nonneg _,fun x => pow_le_pow_left₀ (h.pos x) (h.bound x) _,
    fun x c => by rw [h.shifts]⟩

theorem Invariant.iter {μ : Weights (State n)} (s : Invariant μ) (h : Test B f) (k : ℕ) :
    μ.mean (P^[k] f) = μ.mean f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',s _ _ (h.iter k),ih]

end
end RingGap
