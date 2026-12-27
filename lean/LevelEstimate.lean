import FineLevels

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n J j M m : ℕ} [NeZero n] {A B P : ℝ} {E : Avg (State n)}

theorem wide_mean (hn : 3 ≤ n) (hb : Budget E M B) (hm : m ≤ M)
    (hJ : 2^J ≤ 2*n) (hj : j < J)
    (hl : ((j:ℝ)+1)^4 ≤ child J j)
    (hp : ((j:ℝ)+1)^6 ≤ P*(2:ℝ)^j) :
    ((j:ℝ)+1)^4 * error E m J j ≤ (24*P+3672*B)*n := by
  let W := family n J j
  have hh : ∀ i, Allowed (variance (child J j)) (W i) :=
    fun i => valid hn (child_pos _ _) _
  have hc : ((2^j:ℕ):ℝ) ≤ 3^(j+1) := by
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
  have ht := maximum (Nat.succ_pos j) hc hh m E
  rw [Nat.cast_succ] at ht
  have h2 : 2^j ≤ 2*n := (Nat.pow_le_pow_right (by decide) hj.le).trans hJ
  have hu := hb.level hm h2 (level_arc hJ hj) (child_pos _ _) hl
  let F := E (cost (variance (child J j)) m)
  have hf : 0 ≤ F := by
    rw [show F = _ from variance_total E _ _]
    have hq : 0 ≤ tally E m (modulus (arcLength n (child J j))) :=
      sum_nonneg fun _ _ => Avg.ge _ fun _ => modulus_pos _ _
    have hr : 0 ≤ tally E m peak := sum_nonneg fun _ _ => Avg.ge _ fun _ => peak_pos _
    positivity
  have hP : 0 ≤ P := by
    exact nonneg_of_mul_nonneg_left ((show 0 ≤ ((j:ℝ)+1)^6 by positivity).trans hp)
      (show 0 < (2:ℝ)^j by positivity)
  have h3 := hp.trans (mul_le_mul_of_nonneg_left (show (2:ℝ)^j ≤ 2*n by exact_mod_cast h2) hP)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ (j:ℝ)+1 by simp) (show 5 ≤ 8 by decide)) hf
  change error E m J j ≤ 12*((j:ℝ)+1)^2 + 54*((j:ℝ)+1)*F at ht
  change ((j:ℝ)+1)^8*F ≤ _ at hu
  linarith only [h3,h4,hu,mul_le_mul_of_nonneg_left ht
    (show 0 ≤ ((j:ℝ)+1)^4 by positivity)]

theorem all_levels (hn : 3 ≤ n) (hb : Budget E M B) (hm : m ≤ M)
    (hJ : 2^J ≤ 2*n) (hA : 1 ≤ A) (hB : 1 ≤ B) (hP : 1 ≤ P)
    (hp : ∀ j : ℕ, ((j:ℝ)+1)^6 ≤ P*(2:ℝ)^j)
    (hs : ((J:ℝ)+1)^12 * after E m (fun x => steep x^2) ≤ A*n) (j : ℕ) (hj : j < J) :
    ((j:ℝ)+1)^4 * error E m J j ≤ (24*P+3672*B+4*A)*n := by
  rcases le_total (((j:ℝ)+1)^4) (child J j:ℝ) with hl|hl
  · exact (wide_mean hn hb hm hJ hj hl (hp j)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by linarith only [hA])) (Nat.cast_nonneg _))
  exact (fine_mean hj hl hs).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by linarith only [hB,hP])) (Nat.cast_nonneg _))

end
end RingGap.Sharp
