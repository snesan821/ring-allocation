import SiblingCost

namespace RingGap.Sharp
noncomputable section
open Finset Fit
variable {n J j : ℕ} [NeZero n]

def lengthAt (J j : ℕ) := 2^(J-j)
def child (J j : ℕ) := lengthAt J (j+1)

def node (J j i : ℕ) (z : Vec n) :=
  avg (site 0 (i*lengthAt J j)) (lengthAt J j) z

def family (n : ℕ) [NeZero n] (J j : ℕ) (i : Fin (2^j)) : Vec n :=
  sibling (site 0 (i.val*lengthAt J j)) (child J j)

def level (J j : ℕ) (z : Vec n) := high (family n J j) z

theorem child_pos (J j : ℕ) : 0 < child J j := by unfold child lengthAt; positivity

theorem split_length (hj : j < J) : lengthAt J j = 2*child J j := by
  unfold child lengthAt
  rw [show J-j = J-(j+1)+1 by omega,pow_succ']

omit [NeZero n] in
theorem level_arc (hJ : 2^J ≤ 2*n) (hj : j < J) :
    arcLength n (child J j)*(2:ℝ)^j ≤ 8*n := by
  have he : child J j*2^j*2 = 2^J := by
    unfold child lengthAt
    rw [← pow_add,← pow_succ,show J-(j+1)+j+1 = J by omega]
  have ht := Nat.mul_le_mul_right (2^j) (min_le_right (2*n) (6*child J j))
  rw [Nat.mul_assoc] at ht
  unfold arcLength
  exact_mod_cast (show min (2*n) (6*child J j) * 2^j ≤ 8*n by omega)

theorem branch (hj : j < J) (z : Vec n) {i : ℕ} (hi : i < 2^(j+1)) :
    |node J (j+1) i z - node J j (i/2) z| ≤ level J j z := by
  let t : Fin (2^j) := ⟨i/2,by rw [pow_succ] at hi; omega⟩
  let u : Fin n := site 0 (i/2*lengthAt J j)
  let l := child J j
  have hl : 0 < l := child_pos _ _
  have he : |mix (sibling u l) z| ≤ level J j z :=
    le_sup' (fun t => |mix (family n J j t) z|) (mem_univ t)
  rw [sibling_mix u hl] at he
  have hp : node J j (i/2) z = (avg u l z+avg (site u l) l z)/2 := by
    change avg u (lengthAt J j) z = _
    rw [split_length hj]
    exact avg_split u hl z
  rw [hp]
  change |avg (site 0 (i*l)) l z - _| ≤ _
  have ht : i/2*lengthAt J j = (i/2*2)*l := by
    rw [split_length hj, Nat.mul_assoc]
  rcases show i = i/2*2 ∨ i = i/2*2+1 by omega with h|h
  · have hu : site (0:Fin n) (i*l) = u := by
      unfold u; rw [ht,← h]
    rw [hu,show avg u l z - (avg u l z+avg (site u l) l z)/2 =
      (avg u l z-avg (site u l) l z)/2 by ring]
    exact he
  have hu : site (0:Fin n) (i*l) = site u l := by
    unfold u
    rw [← site_add,ht,← Nat.succ_mul,Nat.succ_eq_add_one,← h]
  rw [hu,show avg (site u l) l z - (avg u l z+avg (site u l) l z)/2 =
    -((avg u l z-avg (site u l) l z)/2) by ring,abs_neg]
  exact he

theorem descend (z : Vec n) (hj : j ≤ J) (i : ℕ) (hi : i < 2^j) :
    |node J j i z - node J 0 0 z| ≤ ∑ q ∈ range j, level J q z := by
  induction j generalizing i with
  | zero => rw [show i = 0 by rw [pow_zero] at hi; omega]; simp
  | succ j ih =>
    rw [sum_range_succ,add_comm _ (level J j z)]
    have he := branch (J := J) (j := j) hj z hi
    have ht := ih (by omega) (i/2) (by rw [pow_succ] at hi; omega)
    exact (abs_sub_le _ (node J j (i/2) z) _).trans (add_le_add he ht)

theorem link (z : Vec n) (hJ : n ≤ 2^J) (i : Fin n) :
    |z i - node J 0 0 z| ≤ ∑ q ∈ range J, level J q z := by
  have hv : site (0:Fin n) i.val = i := by
    unfold site
    rw [zero_add]
    ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt]
  have he : node J J i.val z = z i := by simp [node,lengthAt,avg,hv]
  rw [← he]
  exact descend z (J := J) le_rfl i.val (i.isLt.trans_le hJ)

end
end RingGap.Sharp
