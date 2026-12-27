import SlowVariance

namespace RingGap
noncomputable section
open Finset
variable {α β : Type}

abbrev Kernel (α : Type) := α → Avg α

def evolve (P : Kernel α) : ℕ → α → Avg α
  | 0, x => Avg.point x
  | k+1, x => (P x).bind (evolve P k)

theorem evolve_succ (P : Kernel α) (k : ℕ) (x : α) (f : α → ℝ) :
    evolve P (k+1) x f = P x (fun y => evolve P k y f) := rfl

theorem evolve_last (P : Kernel α) (k : ℕ) (x : α) (f : α → ℝ) :
    evolve P (k+1) x f = evolve P k x (fun y => P y f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (P x).eq fun y => ih y

theorem marginal (P : Kernel α) (Q : ℕ → β → Avg β) (p : α → β)
    (step : ∀ x f, P x (fun z => f (p z)) = Q 1 (p x) f)
    (init : ∀ x f, Q 0 x f = f x)
    (succ : ∀ k x f, Q (k+1) x f = Q k x (fun y => Q 1 y f))
    (k : ℕ) (x : α) (f : β → ℝ) : evolve P k x (fun z => f (p z)) = Q k (p x) f := by
  induction k generalizing f with
  | zero => exact (init _ _).symm
  | succ k ih =>
    rw [evolve_last,succ]
    simp only [step]
    exact ih (fun y => Q 1 y f)

def lawAt (P : Kernel α) (E : Avg α) (k : ℕ) := E.bind (evolve P k)

theorem law_eq (P : Kernel α) (E : Avg α) (k : ℕ) (f : α → ℝ) :
    lawAt P E k f = E (fun x => evolve P k x f) := rfl

theorem drift_sum (P : Kernel α) (E : Avg α) (V D : α → ℝ)
    (h : ∀ x, D x ≤ V x - P x V) (m : ℕ) :
    ∑ j ∈ range m, lawAt P E j D ≤ E V - lawAt P E m V := by
  induction m with
  | zero =>
    change ∑ j ∈ range 0, lawAt P E j D ≤ E V - E V
    rw [sum_range_zero,sub_self]
  | succ m ih =>
    have hs := (lawAt P E m).mono h
    rw [Avg.sub] at hs
    have he : lawAt P E m (fun x => P x V) = lawAt P E (m+1) V := by
      rw [law_eq,law_eq]
      exact E.eq fun x => (evolve_last P m x V).symm
    rw [he] at hs
    rw [sum_range_succ]
    linarith only [hs,ih]

def independent (E : Avg α) : Avg (α × α) := E.bind fun x => E.map (Prod.mk x)

theorem ind_eq (E : Avg α) (f : α × α → ℝ) :
    independent E f = E (fun x => E (fun y => f (x,y))) := rfl

theorem ind_distance {n : ℕ} (E : Avg α) (F : α → Vec n)
    (h : ∀ i, E (fun x => F x i) = 0) :
    independent E (fun p => norm2 (F p.1 - F p.2)) = 2 * E (fun x => norm2 (F x)) := by
  rw [ind_eq]
  simp only [norm2,Avg.sum]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,sub_sq,Avg.add,Avg.sub,Avg.const,Avg.scale,h,mul_zero,sub_zero]
  ring

variable {n : ℕ} [NeZero n]

theorem flat_Z (k : ℕ) (i : Fin n) : chain k (0 : State n) (fun x => Z x i) = 0 := by
  let E := chain k (0 : State n)
  have hm (j : Fin n) : E (load 0) = E (load j) := by
    have h := rotate_chain j k 0 (load 0)
    rw [show turn j 0 = 0 from rfl] at h
    unfold E load at *
    simpa only [turn,zero_add] using h
  have he (j) : E (fun x => Z x j) = E (fun x => Z x i) := by
    unfold Z
    rw [Avg.sub,Avg.sub,← hm i,← hm j]
  have hs : (∑ j, E (fun x => Z x j)) = 0 := by
    rw [← Avg.sum]
    simp only [Z_zero,Avg.const]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))

theorem after_Z (H : ℕ) [NeZero H] (k : ℕ) (i : Fin n) :
    after (start H n) k (fun x => Z x i) = 0 := by
  rw [after_eq,start_eq]
  simp only [← compose,flat_Z,sum_const_zero,zero_div]

theorem later_Z (H : ℕ) [NeZero H] (k : ℕ) (i : Fin n) :
    later (start H n) k (fun x => Z x i) = 0 := by
  rw [later_eq]
  simp only [after_Z,Avg.const]

end
end RingGap
