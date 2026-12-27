import Covariance

namespace RingGap
noncomputable section
variable {n : ℕ} [NeZero n]

def mirror (r : Fin n) (x : State n) : State n := fun j => x (r-j)
def flipMark (r : Fin n) (a : Mark n) : Mark n := (r-a.1-1,!a.2)

theorem flip_twice (r : Fin n) (a : Mark n) : flipMark r (flipMark r a) = a := by
  ext
  · simp only [flipMark]
    abel
  · simp [flipMark]

def flipPerm (r : Fin n) : Equiv.Perm (Mark n) :=
  ⟨flipMark r,flipMark r,flip_twice r,flip_twice r⟩

theorem mirror_update (r : Fin n) (x : State n) (a : Mark n) :
    update (mirror r x) a = mirror r (update x (flipPerm r a)) := by
  have he : r - (a.1+1) = r-a.1-1 := by abel
  have hh : r - pick (mirror r x) a = pick x (flipPerm r a) := by
    simp only [pick,flipPerm,Equiv.coe_fn_mk,flipMark,mirror,he,sub_add_cancel]
    cases a.2 <;> simp <;> split_ifs <;> first | rfl | omega
  funext j
  simp only [update,mirror,addJob,← hh,sub_right_inj]

theorem mirror_chain (r : Fin n) (k : ℕ) (x : State n) (f : State n → ℝ) :
    chain k (mirror r x) f = chain k x (fun y => f (mirror r y)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [chain_succ,chain_succ,← jobs_relabel (flipPerm r) (fun a =>
      chain k (update x a) (fun y => f (mirror r y)))]
    exact Avg.eq _ fun j => by rw [mirror_update,ih]

def wins (i : Mark n) (x : State n) : ℝ := if tilt i x ≤ 0 then 1 else 0

theorem win_flat (i : Mark n) (m : ℕ) :
    1/2 ≤ chain m 0 (wins i) := by
  let r := headV i + footV i
  have he : mirror r 0 = 0 := rfl
  have h (x : State n) : 1 ≤ wins i x + wins i (mirror r x) := by
    have h' : tilt i (mirror r x) = -tilt i x := by
      simp [tilt,load,mirror,r,neg_sub]
    unfold wins
    rw [h']
    split_ifs <;> linarith
  have hs := (chain m 0).ge h
  rw [Avg.add,← mirror_chain,he] at hs
  linarith

theorem win_later (H : ℕ) [NeZero H] (i : Mark n) (k : ℕ) :
    1/2 ≤ later (start H n) k (wins i) := by
  refine later_ge _ fun j _ => ?_
  rw [after_eq]
  change 1/2 ≤ times H (fun l => chain l 0 (fun x => chain j x (wins i)))
  exact Avg.ge _ fun l => by rw [← compose]; exact win_flat _ _

end
end RingGap
