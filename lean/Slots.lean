import Boundary

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def around : Equiv.Perm (Mark n) where
  toFun a := if a.2 then (a.1 + 1, false) else (a.1, true)
  invFun a := if a.2 then (a.1, false) else (a.1 - 1, true)
  left_inv := by rintro ⟨i,_|_⟩ <;> simp
  right_inv := by rintro ⟨i,_|_⟩ <;> simp

theorem prev_ne (hn : 3 ≤ n) (v : Fin n) : v - 1 ≠ v := by
  intro h
  have hh : (1 : Fin n) = 0 := by simpa using (sub_eq_self.mp h)
  have := congrArg Fin.val hh
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  contradiction

theorem slots (hn : 3 ≤ n) (x : State n) (v : Fin n) (g : Mark n → ℝ) :
    ∑ i ∈ cell (pick x) v, g i =
    let z := fun i => if pick x i = v then g i else 0
    z (v-1,false) + (z (v-1,true) + (z (v,false) + z (v,true))) := by
  let S : Finset (Mark n) := {(v-1,false), (v-1,true), (v,false), (v,true)}
  have hsub : cell (pick x) v ⊆ S := by
    rintro ⟨j,b⟩ hi
    rw [mem_cell, pick] at hi
    simp only at hi
    have : j = v ∨ j = v-1 := by
      split at hi
      · exact Or.inl hi
      · exact Or.inr (eq_sub_of_add_eq hi)
    rcases this with rfl|hj
    · cases b <;> simp [S]
    · cases b <;> simp [S, hj]
  have he : cell (pick x) v = S.filter fun i => pick x i = v := by
    ext i
    simp only [mem_filter, mem_cell]
    exact ⟨fun h => ⟨hsub ((mem_cell _).mpr h),h⟩, And.right⟩
  rw [he, sum_filter]
  simp [S, prev_ne hn v]

theorem four_marks (hn : 3 ≤ n) (x : State n) (v : Fin n) :
    ((cell (pick x) v).card : ℝ) ≤ 4 := by
  have h := slots hn x v (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  split_ifs <;> norm_num

theorem slot_shape (hn : 3 ≤ n) (x : State n) (v : Fin n) :
    (pick x (v-1,false) = v → pick x (v-1,true) = v) ∧
    (pick x (v,true) = v → pick x (v,false) = v) := by
  have h : v + 1 ≠ v := by
    intro e
    exact prev_ne hn v (eq_sub_of_add_eq e).symm
  simp [pick, prev_ne hn v, h]
  omega

end
end RingGap
