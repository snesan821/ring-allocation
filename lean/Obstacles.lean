import Rates

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def height (x : State n) (v u w : Fin n) : ℤ :=
  max (x v - x u) 0 + max (x v - x w) 0

def barrier (i : Mark n) (x : State n) : ℝ :=
  if i.2 then (height x (i.1+1) i.1 (i.1+1+1) : ℝ)
  else if x i.1 = x (i.1+1) then 1 else 0

theorem barrier_pos (i : Mark n) (x : State n) : 0 ≤ barrier i x := by
  unfold barrier height
  split_ifs <;> positivity

theorem apart (hn : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  open scoped Fin.NatCast in
    intro h
    have h1 : (Nat.cast 2 : Fin n) = 0 := by
      rw [show 2 = 1+1 from rfl,Nat.cast_add,Nat.cast_one]
      rw [add_assoc] at h
      exact add_eq_left.mp h
    have h2 := congrArg Fin.val h1
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at h2
    contradiction

theorem barrier_hit (hn : 3 ≤ n) (i : Mark n) (x : State n) :
    hit around (pick x) i ↔ barrier i x = 0 := by
  obtain ⟨i,_|_⟩ := i
  · have hi := next_ne hn i
    simp [hit,around,pick,barrier]
    split_ifs <;> simp_all
    all_goals omega
  · have hi := next_ne hn i
    have hj := next_ne hn (i+1)
    have hk := apart hn i
    simp [hit,around,pick,barrier,height,-Int.cast_add]
    split_ifs <;> omega

omit [NeZero n] in
theorem height_change (x : State n) (v u w j : Fin n) (hu : x u < x v) :
    height (addJob x j) v u w - height x v u w ≤
      (if v = j then (if x v < x w then 1 else 2) else 0) - (if u = j then 1 else 0) := by
  have hne : v ≠ u := by intro he; rw [he] at hu; exact lt_irrefl _ hu
  simp only [height,addJob]
  split_ifs <;> omega

theorem barrier_rise (x : State n) (i a : Mark n) : barrier i (update x a) ≤ barrier i x + 2 := by
  obtain ⟨i,_|_⟩ := i
  · simp only [barrier,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> norm_num
  · simp only [barrier,↓reduceIte,update,height,addJob]
    norm_cast
    split_ifs <;> omega

theorem low_cost (hn : 3 ≤ n) (x : State n) (v u w : Fin n)
    (h : (u = v-1 ∧ w = v+1) ∨ (u = v+1 ∧ w = v-1)) (hu : x u < x v) :
    2 ≤ rate x u ∧ (if x v < x w then (1:ℝ) else 2) * rate x v ≤ 2 := by
  have hl : 2 ≤ rate x u := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (up_rates hn x (v-1) (by rwa [sub_add_cancel])).1
    · exact (down_rates hn x v hu).2
  refine ⟨hl,?_⟩
  have he : rate x v = pref (x v) (x w) := by
    have hh : pref (x v) (x u) = 0 := by simp [pref,hu.ne',not_lt.mpr hu.le]
    rw [rate_eq hn]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [hh,zero_add]
    · rw [hh,add_zero]
  rw [he,pref]
  split_ifs <;> norm_num

end
end RingGap
