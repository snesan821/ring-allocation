import Persistent

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open scoped Classical

def separated (h k : ℤ) := h+2 ≤ k ∨ k+2 ≤ h
def candidates (p : PairState n) := (univ : Finset (Mark n × Mark n)).filter fun ij =>
  ∃ h k, separated h k ∧ cuts p h ij.1 ∧ cuts p k ij.2
def wide (p : PairState n) := (candidates p).Nonempty
def sizeR (p : PairState n) (i j : Mark n) : ℝ :=
  1 + (depth p i : ℝ)^2 + (depth p j : ℝ)^2

def radial (p : PairState n) : ℝ :=
  if hw : wide p then
    if opp p then 1 else (candidates p).inf' hw (fun v => sizeR p v.1 v.2)
  else 1

open scoped Fin.NatCast in
theorem cut_exists (p : PairState n) (i j : Fin n) (h : ℤ)
    (hi : deltaW p i ≤ h) (hj : h < deltaW p j) :
    ∃ a, cuts p h a := by
  by_contra! hc
  have hh (k : ℕ) : deltaW p (i+(Nat.cast k : Fin n)) ≤ h := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      by_contra! ht
      exact hc (i+(Nat.cast k : Fin n),false) (.inl ⟨ih,ht⟩)
  have ht := hh (j-i).val
  rw [show i+(Nat.cast (j-i).val : Fin n) = j by simp] at ht
  omega

theorem wide_pair {p : PairState n} {h k : ℤ} {i j : Mark n}
    (hs : separated h k) (hi : cuts p h i) (hj : cuts p k j) :
    (i,j) ∈ candidates p :=
  mem_filter.mpr ⟨mem_univ _,h,k,hs,hi,hj⟩

theorem wide_of_gap {p : PairState n} (h : 3 ≤ gap (deltaW p)) : wide p := by
  obtain ⟨i,j,he⟩ := gap_pair (deltaW p)
  rw [he,load,load] at h
  norm_cast at h
  obtain ⟨a,ha⟩ := cut_exists p j i (deltaW p j) le_rfl (by omega)
  obtain ⟨b,hb⟩ := cut_exists p j i (deltaW p j+2) (by omega) (by omega)
  exact ⟨(a,b),wide_pair (.inl le_rfl) ha hb⟩

theorem sizeR_one (p : PairState n) (i j : Mark n) : 1 ≤ sizeR p i j := by
  unfold sizeR
  linarith only [sq_nonneg (depth p i : ℝ),sq_nonneg (depth p j : ℝ)]

theorem radius_one (p : PairState n) : 1 ≤ radial p := by
  unfold radial
  split
  · split
    · exact le_rfl
    · exact le_inf' _ _ fun v _ => sizeR_one _ _ _
  · exact le_rfl

theorem radius_opp {p : PairState n} (ho : opp p) : radial p = 1 := by
  unfold radial
  split <;> rfl

theorem radius_le {p : PairState n} {h k : ℤ} {i j : Mark n}
    (hs : separated h k) (hi : cuts p h i) (hj : cuts p k j) :
    radial p ≤ sizeR p i j := by
  have hh := wide_pair hs hi hj
  rw [radial,dite_eq_left (show wide p from ⟨_,hh⟩)]
  split
  · exact sizeR_one p i j
  · exact inf'_le _ hh

theorem minimizes {p : PairState n} (hw : wide p) (hq : ¬ opp p) :
    ∃ h k i j, separated h k ∧ cuts p h i ∧ cuts p k j ∧
      depth p j ≤ depth p i ∧ radial p = sizeR p i j := by
  obtain ⟨⟨i,j⟩,hm,he⟩ := exists_mem_eq_inf' hw (fun v => sizeR p v.1 v.2)
  obtain ⟨h,k,hs,hi,hj⟩ := (mem_filter.mp hm).2
  rw [radial,dite_eq_left hw,ite_eq_right hq,he]
  rcases le_total (depth p j) (depth p i) with hle | hle
  · exact ⟨h,k,i,j,hs,hi,hj,hle,rfl⟩
  · exact ⟨k,h,j,i,Or.symm hs,hj,hi,hle,by simp [sizeR,add_right_comm]⟩

theorem two_pos {p : PairState n} (hq : ¬opp p) {h k : ℤ} {i j : Mark n}
    (hs : separated h k) (hi : cuts p h i) (hj : cuts p k j)
    (hle : depth p j ≤ depth p i) : 0 < depth p i := by
  have := depth_zero_le p j
  by_contra! ht
  obtain ⟨a,ha,ha'⟩ := (quiet_zero hq hi (by omega)).1
  obtain ⟨b,hb,hb'⟩ := (quiet_zero hq hj (by omega)).1
  apply hq
  right
  rcases hs with hs | hs
  · exact ⟨a,b,by unfold exchange; omega⟩
  · exact ⟨b,a,by unfold exchange; omega⟩

end
end RingGap
