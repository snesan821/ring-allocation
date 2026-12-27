import Cubic

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {H m : ℕ} [NeZero H]

theorem shifted_fourth (hm : m ≤ H) :
    after (start H n) m (fun x => gap2 x ^ 2) ≤ 10^10 * (n:ℝ)^6 := by
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast NeZero.pos H
  have hq : 1 ≤ (n:ℝ)^6 := one_le_pow₀ (by exact_mod_cast NeZero.pos n)
  rw [after_eq,start_eq,div_le_iff₀ (by positivity)]
  have ht := fourth_sum (n := n) (m+H)
  rw [sum_range_add,Nat.cast_add] at ht
  have hl : 0 ≤ ∑ i ∈ range m, chain i (0 : State n) (fun x => gap2 x ^ 2) :=
    sum_nonneg fun _ _ => Avg.ge _ fun _ => sq_nonneg _
  simp_rw [← compose,Nat.add_comm _ m]
  linarith only [hl,ht,one_le_mul_of_one_le_of_one_le hp hq,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6)]

theorem pair_fourth (p : PairState n) :
    gap2 (deltaW p)^2 ≤ 8 * (gap2 p.1 ^ 2 + gap2 p.2 ^ 2) := by
  have hh := pow_le_pow_left₀ (gap_nonneg _) (deltaW_bound p) 2
  have he : gap2 (deltaW p) ≤ 2 * (gap2 p.1 + gap2 p.2) := by
    unfold gap2
    linarith only [hh,sq_nonneg (gap p.1 - gap p.2)]
  have ht := pow_le_pow_left₀ (show 0 ≤ gap2 (deltaW p) from sq_nonneg _) he 2
  linarith only [ht,sq_nonneg (gap2 p.1 - gap2 p.2)]

theorem tandem_fourth (hm : m ≤ H) :
    tandem (start H n) m (fun p => gap2 (deltaW p)^2) ≤ 10^12 * (n:ℝ)^6 := by
  have ht := (tandem (start H n) m).mono pair_fourth
  rw [Avg.scale,Avg.add,tandem_left _ _ (fun x => gap2 x ^ 2),
    tandem_right _ _ (fun x => gap2 x ^ 2)] at ht
  linarith only [ht,shifted_fourth (n := n) hm,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 6]

theorem tandem_mean_square (H : ℕ) [NeZero H] (k : ℕ) :
    start H n (fun x => meanRange k x ^ 2) ≤
      tandem (start H n) k (fun p => gap2 (deltaW p)) := by
  rw [tandem,law_eq,ind_eq]
  refine Avg.mono _ fun x => ?_
  let E := (start H n).bind fun y => evolve paired k (x,y)
  have hm : meanRange k x ≤ E (fun z => gap (deltaW z)) := by
    exact conditional_mean H k x
  have hp : 0 ≤ meanRange k x := by
    have hs : chain k x (load 0) - chain k x (load 0) ≤ meanRange k x :=
      (le_sup' (fun j => chain k x (load 0) - chain k x (load j)) (mem_univ 0)).trans
      (le_sup' (fun i => univ.sup' univ_nonempty (fun j =>
        chain k x (load i) - chain k x (load j))) (mem_univ 0))
    simpa using hs
  exact (pow_le_pow_left₀ hp hm 2).trans (E.sq _)

end
end RingGap
