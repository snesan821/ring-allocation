import Ranks

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def deltaW (p : PairState n) : State n := p.1 - p.2
def joint (p : PairState n) (i j : Mark n) : PairState n := (update p.1 i,update p.2 j)
def same (p : PairState n) (i : Mark n) := joint p i i
def lo (p : PairState n) (i : Mark n) := deltaW p (pick p.1 i)
def hi (p : PairState n) (i : Mark n) := deltaW p (pick p.2 i)
def J (p : PairState n) : ℝ := spreadJ (deltaW p)

def big (p : PairState n) := ∃ i, lo p i + 2 ≤ hi p i
def exchange (p : PairState n) (i j : Mark n) :=
  hi p i = lo p i + 1 ∧ hi p j = lo p j + 1 ∧ lo p i + 2 ≤ lo p j
def opp (p : PairState n) := big p ∨ ∃ i j, exchange p i j

theorem diff_joint (p : PairState n) (i j : Mark n) :
    deltaW (joint p i j) = transfer (deltaW p) (pick p.1 i) (pick p.2 j) := by
  ext v
  simp only [joint,deltaW,update,transfer,addJob,Pi.sub_apply]
  ring

theorem diff_same (p : PairState n) (i : Mark n) (h : pick p.1 i = pick p.2 i) :
    deltaW (same p i) = deltaW p := by
  ext v
  simp [same,diff_joint,h,transfer,addJob]

def grade (i : Mark n) (x : State n) := x (headV i) - x (footV i)

theorem grade_real (i : Mark n) (x : State n) : (grade i x : ℝ) = tilt i x := by
  simp [grade,tilt,load]

theorem grade_pick (x : State n) (i : Mark n) :
    pick x i = if grade i x ≤ 0 then headV i else footV i := by
  rw [tilted_pick,← grade_real]
  norm_cast

theorem diff_strict (p : PairState n) (i : Mark n) (h : pick p.1 i ≠ pick p.2 i) :
    lo p i < hi p i := by
  unfold lo hi deltaW
  by_cases hx : grade i p.1 ≤ 0 <;> by_cases hy : grade i p.2 ≤ 0 <;>
    simp only [Pi.sub_apply,grade_pick,hx,hy,↓reduceIte] at h ⊢ <;>
    first | contradiction | (unfold grade at hx hy; omega)

theorem J_same (p : PairState n) (i : Mark n) :
    J (same p i) ≤ J p - if lo p i + 2 ≤ hi p i then 4 else 0 := by
  by_cases h : pick p.1 i = pick p.2 i
  · simp [J,diff_same p i h,lo,hi,h]
  · rw [J,same,diff_joint,J]
    exact_mod_cast spread_fall _ _ _ (diff_strict p i h)

theorem J_exchange (p : PairState n) (i j : Mark n) (h : exchange p i j) :
    J (joint p i j) + J (joint p j i) = 2 * J p - 8 := by
  have h1 : pick p.1 i ≠ pick p.2 j := by
    intro e
    have he : lo p i = hi p j := congrArg (deltaW p) e
    unfold exchange at h
    omega
  have h2 : pick p.1 j ≠ pick p.2 i := by
    intro e
    have he : lo p j = hi p i := congrArg (deltaW p) e
    unfold exchange at h
    omega
  simp only [J,diff_joint]
  norm_cast
  rw [spread_transfer _ _ _ h1,spread_transfer _ _ _ h2]
  have hi' : hi p i - 1 = lo p i := by unfold exchange at h; omega
  have hj' : hi p j - 1 = lo p j := by unfold exchange at h; omega
  have hne : lo p i ≠ lo p j := by unfold exchange at h; omega
  unfold hi lo at hi' hj' hne
  rw [hi',hj',ite_eq_right hne,ite_eq_right hne.symm]
  ring

end
end RingGap
