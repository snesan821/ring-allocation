import InversePower

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open scoped Classical

def bonus (p : PairState n) := if wide p then 1/(radial p)^256 else 0

theorem bonus_range (p : PairState n) : 0 ≤ bonus p ∧ bonus p ≤ 1 := by
  have hr := radius_one p
  unfold bonus
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hr) |>.trans
      (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem scaled_gain (hn : 3 ≤ n) {p : PairState n} (hw : wide p) (hq : ¬opp p) :
    radial p ^ 2 + radial p / n ≤ radial p ^ 258 * paired p bonus := by
  have hp : 0 < radial p := by linarith only [radius_one p]
  obtain ⟨hw',hm⟩ := radial_mean hn hw hq
  have hu (a : Mark n) := inverse_bound (radial p) (radial (same p a)) hp
    (by linarith only [radius_one (same p a)])
  have hh := (jobs n).mono hu
  simp only [Avg.add,Avg.scale,Avg.sub,Avg.const] at hh
  rw [paired_quiet p hq]
  simp only [bonus,hw',↓reduceIte]
  refine le_trans ?_ hh
  have h1 := mul_le_mul_of_nonneg_left hm hp.le
  have h2 := radial_second hn hw hq
  rw [show radial p * (radial p + 8/n) = radial p^2 + 8 * (radial p/n) by ring] at h1
  rw [show radial p / (12*n) = (radial p/n)/12 by ring] at h2
  linarith only [h1,h2,show 0 ≤ radial p/n by positivity]

theorem bonus_gain (hn : 3 ≤ n) {p : PairState n} (hw : wide p) (hq : ¬opp p) :
    1 ≤ n * radial p ^ 257 * (paired p bonus - bonus p) := by
  have hp : 0 < radial p := by linarith only [radius_one p]
  have hh := scaled_gain hn hw hq
  rw [bonus,ite_eq_left hw]
  have ht : radial p ^ 258 * (1 / radial p ^ 256) = radial p ^ 2 := by
    rw [show (258:ℕ) = 2 + 256 from rfl,pow_add]
    field_simp
  have he : radial p / n ≤ radial p ^ 258 * (paired p bonus - 1 / radial p ^ 256) := by
    rw [mul_sub,ht]
    linarith only [hh]
  rw [div_le_iff₀ (by positivity),pow_succ (radial p) 257] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

end
end RingGap
