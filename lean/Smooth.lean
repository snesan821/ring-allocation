import Main

namespace RingGap
noncomputable section
open Finset
open Real

/-- The power used below is a positive integer. The offset makes a
unit martingale jump small on the scale of the logarithmic derivative. -/
def pad (p : ℕ) (z : ℝ) := z^2 + 4*(p:ℝ)^2

theorem pad_pos {p : ℕ} (hp : 0 < p) (z : ℝ) : 0 < pad p z := by
  unfold pad
  positivity

theorem power_exp {p : ℕ} {u : ℝ} (hl : 0 ≤ 1+u) (hu : |(p:ℝ)*u| ≤ 1) :
    (1+u)^p ≤ 1 + p*u + ((p:ℝ)*u)^2 := by
  have ht : 1+u ≤ exp u := by linarith only [add_one_le_exp u]
  refine (pow_le_pow_left₀ hl ht p).trans ?_
  rw [← exp_nat_mul]
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le hu)).2]

theorem power_change {p : ℕ} (hp : 0 < p) (z d : ℝ) (hd : |d| ≤ 1) :
    pad p (z+d)^p ≤ pad p z ^ p + ((pad p z)^(p-1) * (2*p*z))*d +
      ((pad p z)^(p-1) * (9*(p:ℝ)^2))*d^2 := by
  let w := pad p z
  let b := (2*z+d)*d
  have hw : 0 < w := pad_pos hp z
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hd2 : d^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have he : pad p (z+d) = w + b := by unfold w pad b; ring
  have hl : 0 ≤ 1 + b/w := by
    rw [show 1 + b/w = (w+b)/w by field_simp,← he]
    exact div_nonneg (pad_pos hp _).le hw.le
  have hu : |(p:ℝ)*(b/w)| ≤ 1 := by
    rw [← mul_div_assoc,abs_div,abs_of_pos hw,div_le_iff₀ hw,one_mul,abs_le]
    unfold b w pad
    constructor <;> nlinarith only [sq_nonneg (z-(p:ℝ)*d),sq_nonneg (z+(p:ℝ)*d),
      mul_le_mul_of_nonneg_left hd2 (sq_nonneg (p:ℝ)),
      mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg (α := ℝ) p),
      h1,sq_nonneg ((p:ℝ)-1)]
  have hh : b^2 ≤ 8*w*d^2 := by
    have : (2*z+d)^2 ≤ 8*w := by
      unfold w pad
      nlinarith only [hd2,h1,sq_nonneg (2*z-d),sq_nonneg ((p:ℝ)-1)]
    rw [show b^2 = (2*z+d)^2*d^2 by unfold b; ring]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have ht : w * (1+b/w)^p ≤ w + (2*p*z)*d + 9*(p:ℝ)^2*d^2 := by
    refine (mul_le_mul_of_nonneg_left (power_exp hl hu) hw.le).trans ?_
    field_simp
    have h2 : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    have hs := mul_le_mul_of_nonneg_right h2 (mul_nonneg hw.le (sq_nonneg d))
    have ha := mul_le_mul_of_nonneg_left hh (sq_nonneg (p:ℝ))
    unfold b at ha ⊢
    linarith only [hs,ha]
  have hs := mul_le_mul_of_nonneg_left ht (pow_nonneg hw.le (p-1))
  have hw' : w^(p-1)*w = w^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [he,show w + b = w*(1+b/w) by field_simp,mul_pow]
  change _ ≤ w^p + w^(p-1)*(2*p*z)*d + w^(p-1)*(9*(p:ℝ)^2)*d^2
  rw [← mul_assoc,hw',mul_add,mul_add,hw'] at hs
  linarith only [hs]

end
end RingGap
