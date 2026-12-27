import Spread

/-! The localized charge keeps the spatial weight even on skipped steps. -/
namespace RingGap.Arc
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def advance (x : State n) (L : ℝ) (a w z : Row n) (i : Mark n) :=
  if hit around (pick x) i then 0 else if a i+1 ≤ L then w i+z i else w i

def bank (L : ℝ) (f w : Row n) :=
  L^2*tv around f + L^2/64*energy (flat n) f -
    ∑ i, pot L (w i) (diff around f i)

def bill (L : ℝ) (f a z : Row n) :=
  ∑ i, (L*(z i*diff around f i) - 129*z i*(a i+1))

theorem scalar (h : Prop) [Decidable h] {L a w z d e q c : ℝ}
    (hl : 0 ≤ L) (ha : 0 ≤ a) (hw : 0 ≤ w) (hwa : w ≤ a) (hwL : w ≤ L)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hd' : d ≤ 1)
    (hc : 0 ≤ c) (hq : 0 ≤ q)
    (yes : h → d^2 ≤ q) (no : ¬h → d ≤ e + c) :
    L*(z*d) - 129*z*(a+1) + pot L w d ≤
    pot L (if h then 0 else if a+1 ≤ L then w+z else w) e +
      (L^2*c + L^2/256*q) := by
  let v := if a+1 ≤ L then w+z else w
  have hv : 0 ≤ v ∧ v ≤ L := by
    unfold v
    split <;> constructor <;> linarith
  have h0 : L*(z*d) - 129*z*(a+1) + pot L w d ≤ pot L v d := by
    unfold v pot
    split
    · linarith only [mul_le_mul_of_nonneg_right hwa hz,mul_le_mul_of_nonneg_right hz' hz,
        mul_nonneg ha hz,hz]
    next h =>
      have ht := mul_le_mul_of_nonneg_left hd' (mul_nonneg hl hz)
      linarith only [ht,mul_le_mul_of_nonneg_right (le_of_not_ge h) hz,hz,mul_nonneg ha hz]
  apply h0.trans
  by_cases hh : h
  · rw [ite_eq_left hh]
    have h1 := (pay L v d).trans (mul_le_mul_of_nonneg_left (yes hh) (by positivity))
    simpa [pot] using h1.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg L) hc))
  rw [ite_eq_right hh]
  change _ ≤ pot L v e + _
  have h1 := mul_le_mul_of_nonneg_left (no hh) (mul_nonneg hl hv.1)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv.2 hc) hl
  unfold pot
  linarith only [h1,h2,mul_nonneg (show 0 ≤ L^2/256 by positivity) hq]

theorem one (hn : 3 ≤ n) (x : State n) {L : ℝ} (hl : 0 ≤ L)
    {f a w z : Row n} (hf : Law f) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ L) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    bill L f a z + bank L (proj (pick x) f) (advance x L a w z) ≤ bank L f w := by
  let p := pick x
  have pt (i : Mark n) :
      L*(z i*diff around f i) - 129*z i*(a i+1) + pot L (w i) (diff around f i) ≤
        pot L (advance x L a w z i) (diff around (proj p f) i) +
        (L^2*dropAt around p f i + L^2/256*cross around p f i) := by
    have hd : diff around f i ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hf.entry (around i),hf.pos i],by linarith [hf.entry i,hf.pos (around i)]⟩
    apply scalar (hit around p i) hl (ha i) (hw i).1 (hw i).2.1 (hw i).2.2
      (hz i).1 (hz i).2 hd (dropAt_nonneg _ _ _ _)
    · unfold cross; split <;> positivity
    · intro h; rw [cross,ite_eq_left h,diff]
    · exact fun h => resident around p f h
  have hs := sum_le_sum (s := univ) fun i _ => pt i
  have h1 := mul_le_mul_of_nonneg_left (drop_total _ _ _ (end_budget x f hn)) (sq_nonneg L)
  have h2 := mul_le_mul_of_nonneg_left (cross_total around (pick x) f (flat n))
    (show 0 ≤ L^2/256 by positivity)
  dsimp only [p] at hs
  unfold bank bill
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs ⊢
  linarith only [hs,h1,h2]

end
end RingGap.Arc
