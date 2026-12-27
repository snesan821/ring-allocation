import RadialMean

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def downhill (p : PairState n) (i : Mark n) :=
  0 < grade i p.1 ∧ 0 < grade i p.2

theorem orient {p : PairState n} (hq : ¬opp p) {h : ℤ} {i : Mark n} (hi : cuts p h i) :
    ∃ u, cuts p h u ∧ depth p u = depth p i ∧ (depth p u = 0 ∨ downhill p u) := by
  rcases (depth_zero_le p i).eq_or_lt with hz|hp
  · exact ⟨i,hi,rfl,.inl hz.symm⟩
  rcases positive_pair hq hp with hs|hs
  · exact ⟨i,hi,rfl,.inr hs⟩
  · exact ⟨turnBit i,bit_cross hi,bit_depth i p,.inr (by
      simp only [downhill,bit_grade,neg_pos]; exact hs)⟩

theorem down_pick {p : PairState n} {i : Mark n} (hd : downhill p i) :
    pick p.1 i = footV i ∧ pick p.2 i = footV i := by
  simp [grade_pick,not_le.mpr hd.1,not_le.mpr hd.2]

theorem cut_fixed {p : PairState n} {i : Mark n} (hd : downhill p i)
    {h : ℤ} {j : Mark n} (hc : cuts p h j) : cuts (same p i) h j := by
  have he := down_pick hd
  rwa [cuts,diff_same p i (he.1.trans he.2.symm)]

theorem grade_job {x : State n} {i : Mark n} {v : Fin n} (he : pick x i = v) (j : Mark n) :
    grade j (update x i) = grade j x + (if headV j = v then 1 else 0)
      - (if footV j = v then 1 else 0) := by
  simp only [grade,update,addJob,he]
  ring

theorem depth_job {p : PairState n} {i : Mark n} (hd : downhill p i) (j : Mark n) :
    depth (same p i) j =
      min |grade j p.1 + (if headV j = footV i then 1 else 0) - (if footV j = footV i then 1 else 0)|
          |grade j p.2 + (if headV j = footV i then 1 else 0) - (if footV j = footV i then 1 else 0)| := by
  simp only [same,joint,depth,grade_job (down_pick hd).1,grade_job (down_pick hd).2]

theorem depth_falls (hn : 3 ≤ n) {p : PairState n} {i : Mark n} (hd : downhill p i) :
    depth (same p i) i = depth p i - 1 := by
  rw [depth_job hd]
  simp only [depth,ends_ne hn i,↓reduceIte,abs_eq_max_neg]
  unfold downhill at hd
  omega

theorem depth_other {p : PairState n} {i : Mark n} (hd : downhill p i) (j : Mark n) :
    depth (same p i) j ≤ depth p j + 1 := by
  rw [depth_job hd]
  simp only [depth,abs_eq_max_neg]
  split_ifs <;> omega

theorem depth_safe {p : PairState n} {i j : Mark n} (hd : downhill p i)
    (hs : headV j ≠ footV i) (ht : footV j ≠ footV i ∨ downhill p j) :
    depth (same p i) j ≤ depth p j := by
  rw [depth_job hd]
  simp only [depth,hs,↓reduceIte,abs_eq_max_neg]
  rcases ht with ht|ht
  · simp [ht]
  · unfold downhill at ht
    split_ifs <;> omega

theorem no_loop {p : PairState n} {i j : Mark n} (hi : downhill p i)
    (hj : downhill p j) (h : headV j = footV i) : headV i ≠ footV j := by
  intro he
  have ha := hi.1
  have hb := hj.1
  rw [grade,he] at ha
  rw [grade,h] at hb
  omega

end
end RingGap
