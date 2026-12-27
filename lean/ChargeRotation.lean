import Spreading

namespace RingGap.Fit
noncomputable section
open Finset
variable {n H : ℕ} [NeZero n] [NeZero H]

def rotatePair (v : Fin n) (p : PairState n) := (turn v p.1,turn v p.2)

theorem rotated_pick (v : Fin n) (x : State n) (a : Mark n) :
    pick (turn v x) a + v = pick x (move v a) := by
  have he : a.1 + 1 + v = a.1 + v + 1 := by ac_rfl
  simp [pick,turn,move,he,ite_add]

theorem rotated_move (v : Fin n) (p : PairState n) (a : Mark n) (b : Bool) :
    splitMove (rotatePair v p) a b = rotatePair v (splitMove p (move v a) b) := by
  have he : pick (turn v p.1) a = pick (turn v p.2) a ↔
      pick p.1 (move v a) = pick p.2 (move v a) := by
    rw [← rotated_pick,← rotated_pick,add_left_inj]
  simp only [splitMove,rotatePair,he,rotate_update]
  split_ifs <;> rfl

theorem rotated_path (v : Fin n) (p : PairState n) (k : ℕ) (f : PairState n → ℝ) :
    evolve splitKernel k (rotatePair v p) f =
      evolve splitKernel k p (fun q => f (rotatePair v q)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ,evolve_succ,split_eq,split_eq]
    simp only [rotated_move,ih]
    exact jobs_relabel (move v) (fun a =>
      (evolve splitKernel k (splitMove p a true) (fun q => f (rotatePair v q)) +
       evolve splitKernel k (splitMove p a false) (fun q => f (rotatePair v q)))/2)

theorem coupled_rotation (v : Fin n) (k : ℕ) (f : PairState n → ℝ) :
    coupled (start H n) k (fun p => f (rotatePair v p)) = coupled (start H n) k f := by
  rw [coupled,law_eq,law_eq,ind_eq,ind_eq]
  simp only [← rotated_path]
  simp only [rotatePair]
  have eq (x : State n) := start_rotate (H := H) v (fun y => evolve splitKernel k (x,y) f)
  simp only [eq]
  exact start_rotate v (fun x => start H n fun y => evolve splitKernel k (x,y) f)

theorem loss_rotation (i j : Fin n) (k : ℕ) :
    coupled (start H n) k (loss (i,false)) = coupled (start H n) k (loss (j,false)) := by
  let v := j-i
  rw [← coupled_rotation (H := H) v k (loss (i,false))]
  refine Avg.eq _ fun p => ?_
  have he (x : State n) : pick (turn v x) (i,false) + v = pick x (j,false) := by
    rw [rotated_pick,show move v (i,false) = (j,false) by simp [move,v]]
  have hf (x : State n) : tilt (i,false) (turn v x) = tilt (j,false) x := by
    have hh : i+1+v = j+1 := by unfold v; abel
    simp [tilt,headV,footV,load,turn,hh,show i+v = j by simp [v]]
  simp only [loss,rotatePair,hf,← he,add_left_inj]

theorem loss_local (j : Fin n) (k : ℕ) :
    (n:ℝ) * coupled (start H n) k (loss (j,false)) ≤ coupled (start H n) k losses := by
  have ht (p : PairState n) : ∑ i, loss (i,false) p ≤ losses p := by
    rw [losses,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_bool]
    exact le_add_of_nonneg_left (loss_pos _ _)
  have h := (coupled (start H n) k).mono ht
  rw [Avg.sum] at h
  simpa only [fun i => loss_rotation (H := H) i j k,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] using h

end
end RingGap.Fit
