import RadialFall

namespace RingGap
noncomputable section
open Finset


theorem tangent_pow (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    1 + k*(u-1) ≤ u^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih hu,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (u-1))]

theorem quadratic_pow (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
    1 + k*z + (k:ℝ)*(k-1)/2*z^2 ≤ (1+z)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1+z) k,Nat.cast_succ]
    have hk : 0 ≤ (k:ℝ)*((k:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos k with h|h
      · simp [h]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))
    linarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+z),
      mul_nonneg hk (show 0 ≤ z^3 by positivity)]

theorem inverse_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x^2 + 256*x*(x-y) + 32640*(max (x-y) 0)^2 ≤ x^258 * (1/y^256) := by
  have ht : 1 + (x-y)/x ≤ x/y := by
    field_simp
    linarith only [sq_nonneg (x-y)]
  have he : x^258 * (1/y^256) = x^2*(x/y)^256 := by
    rw [div_pow,show (258:ℕ) = 2+256 from rfl,pow_add]
    ring
  rw [he]
  rcases le_total x y with hl|hl
  · rw [max_eq_right (sub_nonpos.mpr hl)]
    have hh := tangent_pow (x/y) (by positivity) 256
    norm_num only [Nat.cast_ofNat] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show 1 + 256*((x-y)/x) ≤ (x/y)^256 by linarith only [ht,hh]) (sq_nonneg x))
    field_simp
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hl)]
    have hz := div_nonneg (sub_nonneg.mpr hl) hx.le
    have hh := (quadratic_pow _ hz 256).trans (pow_le_pow_left₀ (by positivity) ht 256)
    norm_num only [Nat.cast_ofNat] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg x))
    field_simp
    linarith

end
end RingGap
