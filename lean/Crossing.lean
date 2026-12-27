import PairKernel

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def cuts (p : PairState n) (h : ℤ) (i : Mark n) :=
  (deltaW p (headV i) ≤ h ∧ h < deltaW p (footV i)) ∨
  (deltaW p (footV i) ≤ h ∧ h < deltaW p (headV i))

def depth (p : PairState n) (i : Mark n) : ℤ :=
  min |grade i p.1| |grade i p.2|

def turnBit (i : Mark n) : Mark n := (i.1,!i.2)

theorem bit_ends (i : Mark n) :
    headV (turnBit i) = footV i ∧ footV (turnBit i) = headV i := by
  obtain ⟨i,_|_⟩ := i <;> exact ⟨rfl,rfl⟩

theorem bit_cross {p : PairState n} {h : ℤ} {i : Mark n} (hc : cuts p h i) :
    cuts p h (turnBit i) := by
  rw [cuts,(bit_ends i).1,(bit_ends i).2]
  exact Or.symm hc

theorem bit_grade (i : Mark n) (x : State n) : grade (turnBit i) x = -grade i x := by
  rw [grade,(bit_ends i).1,(bit_ends i).2,grade,neg_sub]

theorem bit_depth (i : Mark n) (p : PairState n) : depth p (turnBit i) = depth p i := by
  simp [depth,bit_grade]

theorem depth_zero_le (p : PairState n) (i : Mark n) : 0 ≤ depth p i :=
  le_min (abs_nonneg _) (abs_nonneg _)

theorem quiet_unit {p : PairState n} (hq : ¬opp p) {i : Mark n}
    (h : pick p.1 i ≠ pick p.2 i) : hi p i = lo p i + 1 := by
  have h' : ¬lo p i + 2 ≤ hi p i := fun ht => hq (.inl ⟨i,ht⟩)
  have := diff_strict p i h
  omega

theorem wgrade (p : PairState n) (i : Mark n) :
    deltaW p (headV i) - deltaW p (footV i) = grade i p.1 - grade i p.2 := by
  simp only [deltaW,grade,Pi.sub_apply]
  ring

theorem positive_pair {p : PairState n} (hq : ¬opp p) {i : Mark n}
    (h : 0 < depth p i) : (0 < grade i p.1 ∧ 0 < grade i p.2) ∨
    (grade i p.1 < 0 ∧ grade i p.2 < 0) := by
  have ht := wgrade p i
  have he : ¬lo p i + 2 ≤ hi p i := fun ha => hq (.inl ⟨i,ha⟩)
  unfold lo hi at he
  rw [grade_pick,grade_pick] at he
  unfold depth at h
  simp only [abs_eq_max_neg] at h
  split_ifs at he <;> omega

theorem zero_cross {p : PairState n} {h : ℤ} {i : Mark n} (hc : cuts p h i)
    (hz : depth p i = 0) :
    ∃ j, lo p j ≤ h ∧ h < hi p j ∧
      (lo p j = deltaW p (headV i) ∧ hi p j = deltaW p (footV i) ∨
       lo p j = deltaW p (footV i) ∧ hi p j = deltaW p (headV i)) := by
  have ht := wgrade p i
  unfold cuts at hc
  simp only [depth,abs_eq_max_neg] at hz
  by_cases h1 : 0 < grade i p.1 ∨ 0 < grade i p.2
  · use i
    simp only [lo,hi,grade_pick]
    split_ifs <;> omega
  · use turnBit i
    simp only [lo,hi,grade_pick,bit_grade,(bit_ends i).1,(bit_ends i).2]
    split_ifs <;> omega

theorem quiet_zero {p : PairState n} (hq : ¬opp p) {h : ℤ} {i : Mark n}
    (hc : cuts p h i) (hz : depth p i = 0) :
    (∃ j, lo p j = h ∧ hi p j = h+1) ∧
    (deltaW p (headV i) = h ∧ deltaW p (footV i) = h+1 ∨
     deltaW p (headV i) = h+1 ∧ deltaW p (footV i) = h) := by
  obtain ⟨j,h1,h2,he⟩ := zero_cross hc hz
  have hu := quiet_unit hq (i := j) (by
    intro ee
    have : lo p j = hi p j := congrArg (deltaW p) ee
    omega)
  exact ⟨⟨j,by omega,by omega⟩,by omega⟩

end
end RingGap
