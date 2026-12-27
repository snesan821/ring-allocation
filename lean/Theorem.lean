import Polynomial

namespace RingGap
noncomputable section
open Finset


theorem choose_length (n M k : ℕ) :
    ∃ H : ℕ, 0 < H ∧ Long n H M ∧ ((k:ℝ)+2*M)*(2*n) ≤ H := by
  obtain ⟨H,h⟩ := exists_nat_gt
    (max (max (M:ℝ) ((M:ℝ)^2)) (max ((M:ℝ)^2*(2*n^2)) (((k:ℝ)+2*M)*(2*n))))
  simp only [max_lt_iff] at h
  have h1 := Nat.cast_lt.mp h.1.1
  exact ⟨H,by omega,⟨h1.le,h.1.2.le,h.2.1.le⟩,h.2.2.le⟩

theorem all_blocks (n : ℕ) [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    Ready n k 3100 (10^45) := by
  obtain ⟨H,hH,long,hh⟩ := choose_length n (n^3100) k
  have : NeZero H := ⟨ne_of_gt hH⟩
  obtain ⟨m,hm,he⟩ := memory hn long
  refine ⟨m,start H n,hm.le,?_,he,polynomial_cost hn long m hm.le⟩
  have hl : ((k:ℝ)+2*m)*(2*n) ≤ H := by
    refine le_trans ?_ hh
    gcongr
  have hc := start_ready (H := H) hl
  rw [after_eq,after_eq] at hc
  linarith only [hc]

theorem nearRoot : NearRoot :=
  nearRoot_of_blocks 3100 (10^45) (by norm_num) all_blocks

end
end RingGap
