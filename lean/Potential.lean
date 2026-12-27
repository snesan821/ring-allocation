import Bonus

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def potential (p : PairState n) : ℝ := n * J p + 1 - bonus p
def drain (p : PairState n) : ℝ := potential p - paired p potential

theorem potential_pos (p : PairState n) : 0 ≤ potential p := by
  have h : 0 ≤ J p := by
    unfold J spreadJ
    norm_cast
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  exact sub_nonneg.mpr ((bonus_range p).2.trans (le_add_of_nonneg_left (by positivity)))

theorem drain_eq (p : PairState n) :
    drain p = n * (J p - paired p J) + (paired p bonus - bonus p) := by
  unfold drain potential
  rw [Avg.sub,Avg.add,Avg.scale,Avg.const]
  ring

theorem drain_opp {p : PairState n} (ho : opp p) : 1 ≤ drain p := by
  rw [drain_eq]
  have hp := (paired p).ge fun z => (bonus_range z).1
  linarith only [hp,(bonus_range p).2,paired_drop p ho]

theorem drain_quiet {p : PairState n} (hq : ¬opp p) :
    paired p bonus - bonus p ≤ drain p := by
  rw [drain_eq,paired_quiet p hq J]
  apply le_add_of_nonneg_left
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  exact (jobs n).le fun i => sub_nonneg.mp (id_drop p i)

theorem drain_wide (hn : 3 ≤ n) {p : PairState n} (hw : wide p) :
    1 ≤ n * radial p ^ 257 * drain p := by
  have hp := radius_one p
  by_cases ho : opp p
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos n)
        (one_le_pow₀ hp)) (drain_opp ho)
  exact (bonus_gain hn hw ho).trans
    (mul_le_mul_of_nonneg_left (drain_quiet ho) (by positivity))

theorem drain_pos (hn : 3 ≤ n) (p : PairState n) : 0 ≤ drain p := by
  by_cases ho : opp p
  · exact zero_le_one.trans (drain_opp ho)
  by_cases hw : wide p
  · have h := radius_one p
    by_contra! hl
    have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n * radial p ^ 257 by positivity) hl.le
    linarith only [ht,drain_wide hn hw]
  refine le_trans ?_ (drain_quiet ho)
  rw [bonus,ite_eq_right hw,sub_zero]
  exact (paired p).ge fun z => (bonus_range z).1

theorem deltaW_bound (p : PairState n) :
    gap (deltaW p) ≤ gap p.1 + gap p.2 := by
  obtain ⟨i,j,h⟩ := gap_pair (deltaW p)
  rw [h]
  have ht := pair_le_gap p.1 i j
  have hu := pair_le_gap p.2 j i
  simp only [deltaW,load,Pi.sub_apply,Int.cast_sub] at ht hu ⊢
  linarith

theorem spread_bound (w : State n) :
    (spreadJ w : ℝ) ≤ (n:ℝ)^2 * gap w := by
  have aux (i j) : |load i w - load j w| ≤ gap w := by
    exact abs_sub_le_iff.mpr ⟨pair_le_gap w i j,pair_le_gap w j i⟩
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => aux i j
  simp only [spreadJ,Int.cast_sum,Int.cast_abs,Int.cast_sub]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,load] at hh
  linarith only [hh]

theorem potential_start (H : ℕ) [NeZero H] :
    independent (start H n) potential ≤ 2*(n:ℝ)^4 + 1 := by
  have hh (p : PairState n) :
      potential p ≤ (n:ℝ)^3 * (gap p.1 + gap p.2) + 1 := by
    have he : J p ≤ (n:ℝ)^2 * (gap p.1 + gap p.2) :=
      (spread_bound _).trans (mul_le_mul_of_nonneg_left (deltaW_bound p) (sq_nonneg _))
    unfold potential
    linarith only [(bonus_range p).1,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  refine ((independent (start H n)).mono hh).trans ?_
  simp only [ind_eq,Avg.add,Avg.scale,Avg.const]
  have hk : start H n gap ≤ n := by linarith only [start_gap (n := n) H]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (n:ℝ)^3 by positivity)]

end
end RingGap
