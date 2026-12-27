import Potential

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem truncate_gap (x : State n) :
    gap x ≤ (n:ℝ)^3 + tails ((n:ℝ)^2) x := by
  have hh (i : Fin n) : |slope i x| ≤ (n:ℝ)^2 + tail ((n:ℝ)^2) (slope i x) := by
    unfold tail
    split <;> linarith [sq_nonneg (n:ℝ)]
  refine (gap_variation x).trans ?_
  have hs := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold variation tails
  linarith only [hs]

theorem radial_variation {p : PairState n} (hw : wide p)
    {K : ℝ} (h : variation p.1 ≤ K) : radial p ≤ 1+2*K^2 := by
  classical
  obtain ⟨⟨i,j⟩,hm⟩ := hw
  obtain ⟨a,b,hs,hi,hj⟩ := (mem_filter.mp hm).2
  have ht (k : Mark n) : (depth p k : ℝ)^2 ≤ K^2 := by
    have he : |tilt k p.1| ≤ K := by
      rw [tilt_abs]
      exact le_trans (single_le_sum (f := fun v => |slope v p.1|)
        (fun v _ => abs_nonneg _) (mem_univ k.1)) h
    refine (depth_edge p k).1.trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  refine (radius_le hs hi hj).trans ?_
  rw [sizeR]
  linarith only [ht i,ht j]

theorem radial_cutoff (hn : 3 ≤ n) {p : PairState n} (hw : wide p)
    (h : variation p.1 ≤ (n:ℝ)^4) : radial p ≤ (n:ℝ)^9 := by
  have h1 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  refine (radial_variation hw h).trans ?_
  rw [← pow_mul,show (4*2:ℕ) = 8 from rfl,pow_succ (n:ℝ) 8]
  have hh : 1 ≤ (n:ℝ)^8 := one_le_pow₀ (by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)^8 by positivity)]

theorem cutoff_drain (hn : 3 ≤ n) {p : PairState n} (hw : wide p)
    (h : variation p.1 ≤ (n:ℝ)^4) : 1 ≤ (n:ℝ)^2314 * drain p := by
  have ht := radial_cutoff hn hw h
  have hp := radius_one p
  refine (drain_wide hn hw).trans (mul_le_mul_of_nonneg_right ?_ (drain_pos hn p))
  rw [show (2314:ℕ) = 9*257+1 from rfl,pow_succ (n:ℝ) (9*257),pow_mul (n:ℝ) 9 257,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _) (Nat.cast_nonneg _)

theorem cutoff (hn : 3 ≤ n) (p : PairState n) :
    gap (deltaW p) ≤ 3 + tails ((n:ℝ)^2) p.1 + tails ((n:ℝ)^2) p.2 +
      (2/n:ℝ)*variation p.1 + 2*(n:ℝ)^2317*drain p := by
  have hv : 0 ≤ variation p.1 := sum_nonneg fun _ _ => abs_nonneg _
  have hd := drain_pos hn p
  have hp : 0 ≤ (2/n:ℝ)*variation p.1 := by positivity
  have hp' : 0 ≤ 2*(n:ℝ)^2317*drain p := by positivity
  by_cases h : 3 ≤ gap (deltaW p)
  · have hm := (deltaW_bound p).trans (add_le_add (truncate_gap p.1) (truncate_gap p.2))
    by_cases hh : variation p.1 ≤ (n:ℝ)^4
    · have hl := mul_le_mul_of_nonneg_left (cutoff_drain hn (wide_of_gap h) hh)
        (show 0 ≤ (n:ℝ)^3 by positivity)
      rw [mul_one,← mul_assoc,← pow_add,show (3+2314:ℕ) = 2317 from rfl] at hl
      linarith only [hl,hp,hm]
    · have hl := mul_le_mul_of_nonneg_left (le_of_not_ge hh) (show 0 ≤ (2/n:ℝ) by positivity)
      have h1 : (2/n:ℝ)*(n:ℝ)^4 = 2*(n:ℝ)^3 := by field_simp
      rw [h1] at hl
      linarith only [hm,hl,hp']
  · linarith only [h,hp,hp',tails_pos ((n:ℝ)^2) p.1,tails_pos ((n:ℝ)^2) p.2]

end
end RingGap
