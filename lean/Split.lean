import Evolve

namespace RingGap
noncomputable section
open Finset
abbrev PairState (n : ℕ) := State n × State n
variable {n : ℕ} [NeZero n]

-- true means "hold the first copy". The second holds at agreement
-- precisely when the first holds. At a mismatch the coin is flipped.
def splitMove (p : PairState n) (i : Mark n) (b : Bool) : PairState n :=
  (if b then p.1 else update p.1 i,
   if (if pick p.1 i = pick p.2 i then b else !b) then p.2 else update p.2 i)

def splitKernel (p : PairState n) : Avg (PairState n) :=
  (jobs n).bind fun i => coin.map (splitMove p i)

theorem split_eq (p : PairState n) (f : PairState n → ℝ) :
    splitKernel p f = jobs n (fun i => (f (splitMove p i true) + f (splitMove p i false))/2) := rfl

theorem split_first (p : PairState n) (f : State n → ℝ) :
    splitKernel p (fun z => f z.1) = slow 1 p.1 f := by
  change jobs n (fun i => (f p.1 + f (update p.1 i))/2) = (f p.1 + jobs n (fun i => f (update p.1 i)))/2
  simp only [div_eq_mul_inv,Avg.right,Avg.add,Avg.const]

theorem split_second (p : PairState n) (f : State n → ℝ) :
    splitKernel p (fun z => f z.2) = slow 1 p.2 f := by
  rw [split_eq]
  change _ = (f p.2 + jobs n (fun i => f (update p.2 i)))/2
  calc
    _ = jobs n (fun i => (f p.2 + f (update p.2 i))/2) := by
      apply Avg.eq
      intro i
      by_cases h : pick p.1 i = pick p.2 i <;> simp [splitMove,h,add_comm]
    _ = _ := by simp only [div_eq_mul_inv,Avg.right,Avg.add,Avg.const]

theorem split_left (k : ℕ) (p : PairState n) (f : State n → ℝ) :
    evolve splitKernel k p (fun z => f z.1) = slow k p.1 f :=
  marginal _ slow Prod.fst split_first (fun _ _ => rfl) slow_last k p f

theorem split_right (k : ℕ) (p : PairState n) (f : State n → ℝ) :
    evolve splitKernel k p (fun z => f z.2) = slow k p.2 f :=
  marginal _ slow Prod.snd split_second (fun _ _ => rfl) slow_last k p f

def loss (i : Mark n) (p : PairState n) :=
  if pick p.1 i = pick p.2 i then 0 else
    |tilt i p.1 - tilt i p.2| - 1 + 1/(n:ℝ)

def losses (p : PairState n) := ∑ i, loss i p
def dist (p : PairState n) := distance p.1 p.2

theorem mismatch (i : Mark n) (x y : State n) (h : pick x i ≠ pick y i) :
    (Z x (pick x i)-Z y (pick x i)) - (Z x (pick y i)-Z y (pick y i)) =
      -|tilt i x - tilt i y| := by
  rw [tilted_pick,tilted_pick] at h ⊢
  split_ifs at h ⊢ <;> first | contradiction | skip
  · rw [abs_of_nonpos (by linarith : tilt i x - tilt i y ≤ 0)]
    unfold Z tilt
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ tilt i x - tilt i y)]
    unfold Z tilt
    ring

theorem loss_pos (i : Mark n) (p : PairState n) : 0 ≤ loss i p := by
  unfold loss
  split
  · exact le_rfl
  next h =>
    have he : tilt i p.1 ≠ tilt i p.2 := by
      intro he
      rw [tilted_pick,tilted_pick,he] at h
      contradiction
    have h1 : 1 ≤ |tilt i p.1 - tilt i p.2| := by
      unfold tilt load at he ⊢
      norm_cast at he ⊢
      rw [abs_eq_max_neg]; omega
    exact add_nonneg (sub_nonneg.mpr h1) (by positivity)

theorem split_dist (p : PairState n) (i : Mark n) :
    (dist (splitMove p i true) + dist (splitMove p i false))/2 = dist p - loss i p := by
  obtain ⟨x,y⟩ := p
  by_cases h : pick x i = pick y i
  · have hh : distance (update x i) (update y i) = distance x y := by
      unfold distance update
      congr 1
      funext j
      simp only [Pi.sub_apply,Z,mass_job,load_job,add_div,h]
      ring
    simp [splitMove,h,dist,loss,hh]
  · simp only [splitMove,h,↓reduceIte,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      dist,loss,update]
    rw [distance_symm x (addJob y _),Z_shift,Z_shift,distance_symm y x]
    linarith only [mismatch i x y h]

theorem split_drift (p : PairState n) :
    losses p / (2*n:ℝ) ≤ dist p - splitKernel p dist := by
  simp only [split_eq,split_dist,Avg.sub,Avg.const,sub_sub_cancel]
  rw [jobs_sum]; exact le_rfl

end
end RingGap
