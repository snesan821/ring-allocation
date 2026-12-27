import SlopeTarget
import Average

namespace RingGap.Block
noncomputable section
open Real

def excess (q K x : ℝ) := (max (x-K) 0) ^ q

private theorem power (x q : ℝ) (hx : 0 ≤ x) (hq : 3/2 ≤ q) :
    x^q = x * x^(q-1) := by
  have h := Real.rpow_add' (y := 1) (z := q-1) hx (by linarith)
  rwa [show 1 + (q-1) = q by ring,Real.rpow_one] at h

theorem pair {q x y e : ℝ} (hq : 3/2 ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1) (hxy : e*x/4 ≤ y) :
    (1+e/12)*x^q + y^q ≤ (x+y)^q := by
  have ht : 1 + e/12 ≤ (1 + e/4)^(q-1) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+e/4)
      (by linarith : (1:ℝ)/2 ≤ q-1))
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt (by positivity) (by positivity) |>.mpr (by nlinarith)
  have hs : (1+e/12)*x^(q-1) ≤ (x+y)^(q-1) := by
    refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hx _)).trans ?_
    rw [← Real.mul_rpow (by positivity) hx]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  rw [power x q hx hq,power y q hy hq,power (x+y) q (by positivity) hq]
  linarith only [mul_le_mul_of_nonneg_left hs hx,mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) (by linarith : 0 ≤ q-1)) hy]

theorem boost {q a b e K L : ℝ} (hq : 3/2 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (he' : e ≤ 1)
    (hl : 0 ≤ L) (hk : L ≤ K) :
    (1+e/12)*excess q K a + excess q K b ≤
      excess q L (a+b) + e/12*(if b < e*a/4 then excess q K a else 0) := by
  let x := max (a-K) 0
  let y := max (b-K) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have hx' : x ≤ a := max_le (by linarith) ha
  have h0 : 0 ≤ q := by linarith
  have sub : excess q K a + excess q K b ≤ excess q L (a+b) := by
    have hxy : x+y ≤ max (a+b-L) 0 := by
      unfold x y
      cases max_choice (a-K) 0 <;> cases max_choice (b-K) 0 <;>
        linarith [le_max_left (a+b-L) 0,le_max_right (a+b-L) 0]
    have hp := pair hq hx hy (show (0:ℝ) ≤ 0 by norm_num) (by norm_num) (by simpa)
    simpa [excess,x,y] using hp.trans (Real.rpow_le_rpow (by positivity) hxy h0)
  split
  · linarith only [sub]
  next h =>
    rcases le_total a K with h'|h'
    · have hz : excess q K a = 0 := by
        rw [excess,max_eq_right (by linarith),Real.zero_rpow (by linarith)]
      linarith only [sub,hz,congrArg (fun u => e*u) hz]
    have h1 : e*x/4 ≤ b := by
      linarith only [mul_le_mul_of_nonneg_left hx' he,le_of_not_gt h]
    have h2 : x+b ≤ max (a+b-L) 0 := by
      unfold x
      rw [max_eq_left (by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)
    have h3 := (pair hq hx hb he he' h1).trans (Real.rpow_le_rpow (by positivity) h2 h0)
    have h4 : y^q ≤ b^q := Real.rpow_le_rpow hy (max_le (by linarith) hb) h0
    change (1+e/12)*x^q + y^q ≤ (max (a+b-L) 0)^q + e/12*0
    linarith only [h3,h4]

/-- A uniform contraction, assuming the exceptional excess estimate. -/
theorem contract {α : Type} (P : Avg α) (a b : α → ℝ) {q e K L H T : ℝ}
    (hq : 3/2 ≤ q) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : 0 ≤ e) (he' : e ≤ 1) (hl : 0 ≤ L) (hk : L ≤ K)
    (hs : P (fun i => excess q K (b i)) = P (fun i => excess q K (a i)))
    (small : H * e ≤ 1/4)
    (err : P (fun i => if b i < e*a i/4 then excess q K (a i) else 0) ≤
      H*e * P (fun i => excess q L (a i+b i)) + T) :
    (2+e/12) * P (fun i => excess q K (a i)) ≤
      (1+e/48) * P (fun i => excess q L (a i+b i)) + e/12*T := by
  have h := P.mono fun i => boost hq (ha i) (hb i) he he' hl hk
  rw [Avg.add,Avg.add,Avg.scale,Avg.scale,hs] at h
  have hp : 0 ≤ P (fun i => excess q L (a i+b i)) :=
    P.ge fun _ => Real.rpow_nonneg (le_max_right _ _) _
  have h1 := err.trans (add_le_add_left (mul_le_mul_of_nonneg_right small hp) T)
  linarith only [h,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ e/12)]

end
end RingGap.Block
