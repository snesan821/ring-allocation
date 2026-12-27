import LevelEstimate

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n J m : ℕ} [NeZero n] {C : ℝ} {E : Avg (State n)}

theorem chain_square (J : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ range J, F j)^2 ≤ 2*∑ j ∈ range J, ((j:ℝ)+1)^2 * F j^2 := by
  have he (j) : F j^2 ≤ invSquare j*(((j:ℝ)+1)^2 * F j^2) := by
    rw [invSquare,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  have ht := sum_sq_le_sum_mul_sum_of_sq_le_mul (range J)
    (fun i _ => (inv_pos i).le)
    (fun j _ => show 0 ≤ ((j:ℝ)+1)^2*F j^2 by positivity) (fun j _ => he j)
  exact ht.trans (mul_le_mul_of_nonneg_right (square_sum J) (sum_nonneg fun _ _ => by positivity))

def treeSum (J : ℕ) (z : Vec n) := ∑ j ∈ range J, level J j z

theorem tree_cost (hc : 0 ≤ C)
    (hl : ∀ j < J, ((j:ℝ)+1)^4 * error E m J j ≤ C*n) :
    endpoints E m (fun q => treeSum J (noiseVec m q)^2) ≤ 4*C*n := by
  have ht := (endpoints E m).mono fun q => chain_square J fun j => level J j (noiseVec m q)
  simp only [Avg.scale,Avg.sum] at ht
  have he (j) (hj : j ∈ range J) :
      ((j:ℝ)+1)^2 * error E m J j ≤ invSquare j*(C*n) := by
    rw [invSquare,one_div,le_inv_mul_iff₀ (by positivity)]
    linarith only [hl j (mem_range.mp hj)]
  have hs := sum_le_sum he
  rw [← sum_mul] at hs
  change endpoints E m (fun q => treeSum J (noiseVec m q)^2) ≤
    2*∑ j ∈ range J, ((j:ℝ)+1)^2 * error E m J j at ht
  linarith only [ht,hs,mul_le_mul_of_nonneg_right (square_sum J) (show 0 ≤ C*n by positivity)]

theorem gap_tree (hJ : n ≤ 2^J) (m : ℕ) (q : PairState n) :
    gap2 q.2 ≤ 2*meanRange m q.1^2 + 8*treeSum J (noiseVec m q)^2 := by
  obtain ⟨i,j,he⟩ := gap_pair q.2
  have hm : chain m q.1 (load i) - chain m q.1 (load j) ≤ meanRange m q.1 :=
    (le_sup' (fun j => chain m q.1 (load i) - chain m q.1 (load j)) (mem_univ j)).trans
      (le_sup' (fun i => univ.sup' univ_nonempty (fun j =>
        chain m q.1 (load i) - chain m q.1 (load j))) (mem_univ i))
  have ht : gap q.2 ≤ meanRange m q.1 + 2 * treeSum J (noiseVec m q) := by
    have hu := (abs_le.mp (link (noiseVec m q) hJ i)).2
    have hl := (abs_le.mp (link (noiseVec m q) hJ j)).1
    change dev m q.1 i q.2 - _ ≤ treeSum J (noiseVec m q) at hu
    change -treeSum J (noiseVec m q) ≤ dev m q.1 j q.2 - _ at hl
    unfold dev at hu hl
    linarith only [he,hm,hu,hl]
  unfold gap2
  linarith only [pow_le_pow_left₀ (gap_nonneg _) ht 2,
    sq_nonneg (meanRange m q.1 - 2*treeSum J (noiseVec m q))]

theorem chain_gap (hJ : n ≤ 2^J) (hc : 0 ≤ C)
    (hl : ∀ j < J, ((j:ℝ)+1)^4 * error E m J j ≤ C*n)
    (hm : E (fun x => meanRange m x ^ 2) ≤ 10^130 * (n:ℝ)) :
    after E m gap2 ≤ (2*10^130+32*C)*n := by
  have ht := (endpoints E m).mono (gap_tree hJ m)
  rw [Avg.add,Avg.scale,Avg.scale] at ht
  have he : endpoints E m (fun q => meanRange m q.1 ^ 2) = E (fun x => meanRange m x ^ 2) :=
    E.eq fun x => (chain m x).const (meanRange m x ^ 2)
  rw [he] at ht
  change after E m gap2 ≤ _ at ht
  linarith only [ht,hm,tree_cost hc hl]

end
end RingGap.Sharp
