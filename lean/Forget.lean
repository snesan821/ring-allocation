import Cutoff

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def tandem (E : Avg (State n)) := lawAt paired (independent E)

theorem tandem_left (E : Avg (State n)) (k : ℕ) (f : State n → ℝ) :
    tandem E k (fun z => f z.1) = after E k f := by
  rw [tandem,law_eq,ind_eq]
  simp only [paired_left,Avg.const]
  rfl

theorem tandem_right (E : Avg (State n)) (k : ℕ) (f : State n → ℝ) :
    tandem E k (fun z => f z.2) = after E k f := by
  rw [tandem,law_eq,ind_eq]
  simp only [paired_right,Avg.const]
  rfl

theorem conditional_mean (H : ℕ) [NeZero H] (k : ℕ) (x : State n) :
    meanRange k x ≤ start H n (fun y => evolve paired k (x,y) (fun z => gap (deltaW z))) := by
  refine sup'_le _ _ fun i _ => sup'_le _ _ fun j _ => ?_
  have hh (p : PairState n) :
      (load i p.1 - load i p.2) - (load j p.1 - load j p.2) ≤ gap (deltaW p) := by
    simpa only [load,deltaW,Pi.sub_apply,Int.cast_sub] using pair_le_gap (deltaW p) i j
  have ht := (start H n).mono fun y => (evolve paired k (x,y)).mono hh
  simp only [Avg.sub,paired_left,paired_right,Avg.const] at ht
  have h1 := after_Z (n := n) H k i
  have h2 := after_Z (n := n) H k j
  simp only [Z,Avg.sub,after_eq] at h1 h2
  linarith only [ht,h1,h2]

theorem tandem_mean (H : ℕ) [NeZero H] (k : ℕ) :
    start H n (meanRange k) ≤ tandem (start H n) k (fun p => gap (deltaW p)) := by
  rw [tandem,law_eq,ind_eq]
  refine Avg.mono _ fun x => ?_
  exact conditional_mean H k x

theorem tandem_cutoff (hn : 3 ≤ n) (H : ℕ) [NeZero H] (k : ℕ) (hk : k ≤ H) :
    start H n (meanRange k) ≤ 7 + 2*after (start H n) k (tails ((n:ℝ)^2)) +
      2*(n:ℝ)^2317*tandem (start H n) k drain := by
  have ht := (tandem (start H n) k).mono (cutoff hn)
  simp only [Avg.add,Avg.scale,Avg.const,tandem_left,tandem_right] at ht
  have hv := mul_le_mul_of_nonneg_left (shifted_variation (n := n) hk)
    (show 0 ≤ (2/n:ℝ) by positivity)
  rw [show (2/n:ℝ)*(2*n) = 4 by field_simp; ring] at hv
  linarith only [ht,hv,tandem_mean (n := n) H k]

theorem good_count (H : ℕ) [NeZero H] {d : ℕ} (hd : d+4 ≤ 3100) :
    ∃ k < n^3100, (n:ℝ)^d*tandem (start H n) k drain ≤ 3 := by
  let E := independent (start H n)
  have hs := drift_sum paired E potential drain (fun _ => le_rfl) (n^3100)
  have he := (lawAt paired E (n^3100)).ge potential_pos
  have hl : ∑ j ∈ range (n^3100), tandem (start H n) j drain ≤ 3*(n:ℝ)^4 := by
    change ∑ j ∈ range (n^3100), lawAt paired E j drain ≤ _
    have hu : E potential ≤ 2*(n:ℝ)^4 + 1 := potential_start _
    have hn : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast NeZero.pos n)
    linarith only [hs,he,hu,hn]
  by_contra! hh
  have hlt := sum_lt_sum_of_nonempty (s := range (n^3100)) (show (range (n^3100)).Nonempty from ⟨0,mem_range.mpr (pow_pos (NeZero.pos n) _)⟩)
    (fun j hj => hh j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,← mul_sum] at hlt
  have ht := mul_le_mul_of_nonneg_left hl (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d)
  rw [mul_left_comm,← pow_add] at ht
  have hpow : (n:ℝ)^(d+4) ≤ (n:ℝ)^3100 :=
    pow_le_pow_right₀ (by exact_mod_cast NeZero.pos n) hd
  linarith only [ht,hlt,hpow]

end
end RingGap
