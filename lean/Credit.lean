import Charge

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n] (x : State n) (L b u : ℝ) (f w z a : Mark n → ℝ)

def age (i : Mark n) := older (hit around (pick x) i) (a i)
def nextW (i : Mark n) := carry (hit around (pick x) i) (a i) (w i) (z i) b

def credit : ℝ :=
  L*(b+1)*tv around f + L^2/64 * energy u f -
    ∑ i, pot L (w i) (diff around f i)

theorem credit_nonneg (hl : 0 ≤ L) (hb : 0 < b) : 0 ≤ credit L b u f w := by
  apply sub_nonneg.mpr
  have h : ∑ i, diff around f i ^ 2 ≤ 4 * energy u f := by
    calc
      _ ≤ ∑ i, (2 * (f (around i)-u)^2 + 2 * (f i-u)^2) := by
        refine sum_le_sum fun i _ => ?_
        rw [diff,sq_abs]
        linarith [sq_nonneg (f (around i) + f i - 2*u)]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp around (fun i => (f i-u)^2)]
        unfold energy
        ring
  have ht : 0 ≤ tv around f := sum_nonneg fun _ _ => abs_nonneg _
  have hp := sum_le_sum (s := univ) fun i _ => pay L (w i) (diff around f i)
  rw [← mul_sum] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left h (show 0 ≤ L^2/256 by positivity),
    show 0 ≤ L*(b+1)*tv around f by positivity]

theorem tv_mono (hn : 3 ≤ n) : tv around (proj (pick x) f) ≤ tv around f := by
  apply sub_nonneg.mp
  exact le_trans (sum_nonneg fun i _ => dropAt_nonneg _ _ _ i)
    (drop_total _ _ _ (end_budget x f hn))

theorem spend (hn : 3 ≤ n) (hl : 0 ≤ L) (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ b+1)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    L * (∑ i, z i * diff around f i) + credit L b u (proj (pick x) f) (nextW x b w z a) ≤
    credit L b u f w + ∑ i, (128*z i + L/b*diff around f i) * (a i + 1) := by
  let p := pick x
  have point (i : Mark n) :
      L * (z i * diff around f i) + pot L (w i) (diff around f i) ≤
        pot L (nextW x b w z a i) (diff around (proj p f) i) +
        (L*(b+1)*dropAt around p f i + L^2/256*cross around p f i) +
        (128*z i + L/b*diff around f i) * (a i + 1) := by
    have hq : 0 ≤ cross around p f i := by unfold cross; split <;> positivity
    have hh : hit around p i → diff around f i ^ 2 ≤ cross around p f i :=
      fun h => by rw [cross, ite_eq_left h]
    obtain ⟨hw0,hwa,hwb⟩ := hw i
    have h := charge _ hl hb (ha i) hw0 hwa hwb (hz i).1 (hz i).2
      (show 0 ≤ diff around f i from abs_nonneg _) (dropAt_nonneg around p f i) hq hh (fun h => resident around p f h)
    unfold nextW
    change L * (z i * diff around f i) + _ ≤
      pot L (carry (hit around p i) (a i) (w i) (z i) b) _ + _ + _
    linarith only [h, (hz i).1,
      mul_nonneg (div_nonneg hl hb.le) (show 0 ≤ diff around f i from abs_nonneg _)]
  have hs := sum_le_sum (s := univ) fun i _ => point i
  simp only [sum_add_distrib, ← mul_sum] at hs
  have h1 := mul_le_mul_of_nonneg_left (drop_total _ _ _ (end_budget x f hn))
    (show 0 ≤ L*(b+1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (cross_total around (pick x) f u)
    (show 0 ≤ L^2/256 by positivity)
  dsimp only [p] at hs
  unfold credit
  linarith only [hs,h1,h2]

end
end RingGap
