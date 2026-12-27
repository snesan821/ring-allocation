import Bounds

/-! Finite averages as positive, normalized linear functionals. -/
namespace RingGap
noncomputable section
open Finset

structure Avg (α : Type) where
  eval : (α → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ c f, eval (fun x => c * f x) = c * eval f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g

namespace Avg
variable {α β : Type}
instance : CoeFun (Avg α) (fun _ => (α → ℝ) → ℝ) := ⟨eval⟩

def point (a : α) : Avg α where
  eval f := f a
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h a

def uniform (α : Type) [Fintype α] [Nonempty α] : Avg α where
  eval f := (∑ x, f x) / (Fintype.card α : ℝ)
  const c := by
    have hp := Fintype.card_pos (α := α)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  add f g := by rw [sum_add_distrib, add_div]
  scale c f := by rw [← mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

variable (E : Avg α)

def bind (k : α → Avg β) : Avg β where
  eval f := E fun a => k a f
  const c := by simp only [const]
  add f g := by simp only [add]
  scale c f := by simp only [scale]
  mono h := E.mono fun a => (k a).mono h

def map (f : α → β) := E.bind fun x => point (f x)

theorem eq {f g : α → ℝ} (h : ∀ x, f x = g x) : E f = E g := congrArg _ (funext h)

theorem sub (f g : α → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp only [sub_eq_add_neg,add]
  rw [← neg_one_mul (E g), ← scale]
  simp only [neg_one_mul]

theorem right (f : α → ℝ) (c : ℝ) : E (fun x => f x * c) = E f * c := by
  simp only [mul_comm _ c, scale]

theorem sum (s : Finset β) (f : β → α → ℝ) :
    E (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [sum_insert hi,add,ih]

theorem le {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : E f ≤ c :=
  (E.mono h).trans_eq (E.const c)

theorem ge {f : α → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ E f :=
  (E.const c).symm.trans_le (E.mono h)

theorem sq (f : α → ℝ) : E f ^ 2 ≤ E (fun x => f x ^ 2) := by
  have h := E.mono (f := fun x => (2 * E f) * f x - E f ^ 2) (g := fun x => f x ^ 2)
    (fun x => by linarith [sq_nonneg (f x - E f)])
  rw [sub,scale,const] at h
  linarith

theorem exp (f : α → ℝ) : Real.exp (E f) ≤ E (fun x => Real.exp (f x)) := by
  have h := E.mono (f := fun x => (f x - E f + 1) * Real.exp (E f))
      (g := fun x => Real.exp (f x)) fun x => by
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    exact Real.add_one_le_exp _
  rwa [right,add,sub,const,const,sub_self,zero_add,one_mul] at h

end Avg

variable {n : ℕ} [NeZero n]
def update (x : State n) (a : Mark n) := addJob x (pick x a)
def jobs (n : ℕ) [NeZero n] := Avg.uniform (Mark n)

theorem jobs_sum (f : Mark n → ℝ) : jobs n f = (∑ i, f i) / (2*n : ℝ) := by
  simp [jobs, Avg.uniform, mul_comm]

theorem P_eq (x : State n) (f : State n → ℝ) : P f x = jobs n (fun i => f (update x i)) :=
  (jobs_sum _).symm

def chain : ℕ → State n → Avg (State n)
  | 0, x => Avg.point x
  | k+1, x => (jobs n).bind fun a => chain k (update x a)

theorem chain_eq (k : ℕ) (x : State n) (f : State n → ℝ) :
    chain k x f = P^[k] f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', P_eq]
    exact (jobs n).eq fun i => ih _

-- k updates, with the state immediately before each job and the final state.
abbrev History (n : ℕ) := List (State n) × State n

def history : ℕ → State n → Avg (History n)
  | 0, x => Avg.point ([],x)
  | k+1, x => (jobs n).bind fun a =>
      (history k (update x a)).map fun t => (x :: t.1,t.2)

theorem history_succ (k : ℕ) (x : State n) (f : History n → ℝ) :
    history (k+1) x f =
      jobs n fun a => history k (update x a) fun t => f (x :: t.1,t.2) := rfl

theorem chain_succ (k : ℕ) (x : State n) (f : State n → ℝ) :
    chain (k+1) x f = jobs n fun a => chain k (update x a) f := rfl

end
end RingGap
