import ChargeRotation

namespace RingGap.Fit
noncomputable section
open Finset
variable {n H R : ℕ} [NeZero n] [NeZero H] {a b : ℝ}

def full (h : Regime n R a) (i : Fin n) (x : State n) :=
  if sensor h i x = 1 then (1:ℝ) else 0

theorem full_unit (h : Regime n R a) (i : Fin n) (x : State n) :
    0 ≤ full h i x ∧ full h i x ≤ 1 := by unfold full; split <;> norm_num

theorem comparison (h : Regime n R a) (i j : Fin n) (hb : 4 ≤ b) (x y z : State n) :
    (b/2*full h i x)*wins (j,false) z ≤ loss (j,false) (y,z) +
      (b/2*full h i x)*(sensor h i x - sensor h i y) +
      b/2*(sensor h i y*low b j y) := by
  have hp := loss_pos (j,false) (y,z)
  obtain ⟨hl,_,hu⟩ := sensor_unit h i y
  have ht : 0 ≤ b/2 := by linarith
  have hs : 0 ≤ low b j y := by unfold low; split <;> norm_num
  have hz := mul_nonneg ht (mul_nonneg hl hs)
  unfold full
  split
  next hx =>
    rw [hx,mul_one]
    have hm := win_loss h.ring (j,false) y z (show 2 ≤ b/2 by linarith)
    have hr := mul_nonneg ht (sub_nonneg.mpr hu)
    unfold wins at hm ⊢
    split
    next hw =>
      rw [ite_eq_left hw,mul_one,excess,plus] at hm
      change max (slope j y-b/2) 0 ≤ _ at hm
      unfold low
      split
      · linarith only [hp]
      next hg => linarith only [hp,hr,hg,(le_max_left _ _).trans hm]
    · linarith only [hp,hr,hz]
  · linarith only [hp,hz]

theorem compare_mean (h : Regime n R a) (i j : Fin n) (hb : 4 ≤ b) (k : ℕ) :
    b/4*start H n (full h i) ≤ coupled (start H n) k (loss (j,false)) +
      b/2*start H n (fun x => full h i x * (sensor h i x - slow k x (sensor h i))) +
      b/2*later (start H n) k (fun y => sensor h i y*low b j y) := by
  let E := start H n
  let F := fun y => sensor h i y * low b j y
  have step (p : PairState n) :
      b/2*full h i p.1*slow k p.2 (wins (j,false)) ≤
        evolve splitKernel k p (loss (j,false)) +
        b/2*(full h i p.1*(sensor h i p.1-slow k p.1 (sensor h i))) +
        b/2*slow k p.1 F := by
    have ht := (evolve splitKernel k p).mono fun q => comparison h i j hb p.1 q.1 q.2
    rw [Avg.scale,split_right,Avg.add,Avg.add,Avg.scale,Avg.sub,Avg.const,split_left,
      Avg.scale,split_left _ _ F] at ht
    simp only [mul_assoc] at ht ⊢
    exact ht
  have hv := (independent E).mono step
  rw [Avg.add,Avg.add,Avg.scale,Avg.scale] at hv
  have hi (f : State n → ℝ) : independent E (fun p => f p.1) = E f := by
    rw [ind_eq]; simp only [Avg.const]
  have he : independent E (fun p => b/2*full h i p.1*slow k p.2 (wins (j,false))) =
      b/2*E (full h i)*later E k (wins (j,false)) := by
    rw [ind_eq]; simp only [Avg.scale,Avg.right]; rfl
  rw [he,hi (fun x => full h i x*(sensor h i x-slow k x (sensor h i))),
    hi (fun x => slow k x F)] at hv
  refine le_trans ?_ hv
  have hz : 0 ≤ E (full h i) := Avg.ge _ fun _ => (full_unit _ _ _).1
  have ht := mul_le_mul_of_nonneg_left (win_later (n := n) H (j,false) k)
    (mul_nonneg (by linarith : 0 ≤ b/2) hz)
  unfold E at *
  linarith only [ht]

end
end RingGap.Fit
