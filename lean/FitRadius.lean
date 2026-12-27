import FitDrift
import Overshoot

namespace RingGap.Fit
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n] {E : Finset (Fin n)} {a B : ℝ} {x : State n} {w : Field n}

def radius (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (x : State n) :=
  √(energy hn E ha x)

theorem radius_sq (hn : 3 ≤ n) (ha : 0 < a) (hw : Certificate E a x w) :
    radius hn E ha x ^ 2 = err w := by
  rw [radius,energy_eq hn ha hw,sq_sqrt (show 0 ≤ err w from sum_nonneg fun _ _ => sq_nonneg _)]

theorem radius_move (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (x : State n) (v : Fin n) :
    |radius hn E ha (addJob x v) - radius hn E ha x| ≤ 1 := by
  obtain ⟨w,hw⟩ := exists_certificate hn E ha x
  obtain ⟨u,hu⟩ := exists_certificate hn E ha (addJob x v)
  have bound (f : Field n) : residual f v ^ 2 ≤ err f :=
    single_le_sum (f := fun j => residual f j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
  have h := (increment hw hu).2
  have ht := least hw _ hu.bound
  have he (i) : load i x - fitted (addJob x v) u i =
      residual u i - if i = v then 1 else 0 := by rw [fitted,load_job]; ring
  simp only [he,sub_sq,mul_ite,mul_one,mul_zero,ite_pow,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,↓reduceIte,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at ht
  have hp : 0 ≤ radius hn E ha x := sqrt_nonneg _
  have hq : 0 ≤ radius hn E ha (addJob x v) := sqrt_nonneg _
  change err w ≤ err u - 2*residual u v + 1 at ht
  have hl := bound w
  have hr := bound u
  rw [← radius_sq hn ha hw,← radius_sq hn ha hu] at h ht
  rw [← radius_sq hn ha hw] at hl
  rw [← radius_sq hn ha hu] at hr
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h,le_of_sq_le_sq hl hp]
  · apply sub_le_iff_le_add.mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [← neg_sq] at hr
    linarith only [ht,le_of_sq_le_sq hr hq]

def weight (B z : ℝ) := plus B z / z

theorem weight_bounds (hb : 0 < B) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ weight B z ∧ weight B z ≤ 1 ∧ weight B z * z = plus B z := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    simp [weight,plus,hb.le]
  have hl : plus B z ≤ z := max_le (by linarith) hz
  exact ⟨div_nonneg (plus_pos _ _) hz, (div_le_one h).mpr hl,div_mul_cancel₀ _ h.ne'⟩

theorem weight_high (hb : 0 < B) {z : ℝ} (hz : 2*B ≤ z) : 1/2 ≤ weight B z := by
  rw [weight,le_div_iff₀ (by linarith : 0 < z)]
  exact le_trans (by linarith) (le_max_left _ _)

theorem radius_hinge (hb : 2 ≤ B) {z y : ℝ} (hz : 0 ≤ z) (hm : |y-z| ≤ 1) :
    plus B y ^ 2 - plus B z ^ 2 ≤ weight B z * (y^2-z^2) +
      if B/2 ≤ z then 1 else 0 := by
  obtain ⟨hp,_,he⟩ := weight_bounds (by linarith : 0 < B) hz
  split
  · have ht := plus_step B z y
    rw [← he] at ht ⊢
    have h := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs,one_pow] at h
    linarith only [ht,h,mul_nonneg hp (sq_nonneg (y-z))]
  next h =>
    push Not at h
    have hy : y ≤ B := by linarith [(abs_le.mp hm).2]
    simp [weight,plus,sub_nonpos.mpr hy,show z-B ≤ 0 by linarith]

end
end RingGap.Fit
