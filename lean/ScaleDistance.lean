import SpatialWindow
import Mathlib.Data.Nat.Log

namespace RingGap.Sharp
noncomputable section
open Finset Real

theorem poly_exp (p : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ((j:ℝ)+1)^p ≤ C*b^j := by
  have hp := zero_lt_one.trans hb
  have hi : ‖b⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ hb
  let f (j : ℕ) := (j:ℝ)^p * b⁻¹^j
  have hs : Summable f := summable_pow_mul_geometric_of_norm_lt_one p hi
  let C := (∑' j, f j) * b
  have ht (j : ℕ) : ((j:ℝ)+1)^p ≤ C*b^j := by
    have h := hs.le_tsum (j+1) (fun i _ => by unfold f; positivity)
    change ((j+1:ℕ):ℝ)^p * b⁻¹^(j+1) ≤ ∑' j, f j at h
    rw [Nat.cast_succ,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),pow_succ'] at h
    rwa [show C*b^j = (∑' j, f j)*(b*b^j) by unfold C; ring]
  exact ⟨C,by simpa using ht 0,ht⟩

def weight (j : ℕ) := ((j:ℝ)+1)^10

theorem weight_one (j : ℕ) : 1 ≤ weight j := one_le_pow₀ (by simp)

theorem weight_cost (p : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, (2:ℝ)^j ≤ 2*(weight j)^p → weight j ≤ C := by
  obtain ⟨C,hc,ht⟩ := poly_exp (10*(p+1)) (by norm_num : (1:ℝ) < 2)
  refine ⟨2*C,by linarith,fun j h => ?_⟩
  have hu := ht j
  rw [pow_mul,pow_succ] at hu
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^j)
  unfold weight at *
  linarith only [hu,mul_le_mul_of_nonneg_right h (show 0 ≤ ((j:ℝ)+1)^10 by positivity)]

def center (n : ℕ) := Nat.log 2 (n^3)
def distance (b m : ℕ) := (b-m)+(m-b)

theorem distant {n : ℕ} (hn : 3 ≤ n) (m : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : 2*x ≤ (2:ℝ)^distance (center n) m) :
    ((2^m:ℕ):ℝ)*x ≤ (n:ℝ)^3 ∨ (n:ℝ)^3*x ≤ ((2^m:ℕ):ℝ) := by
  push_cast
  rcases le_total m (center n) with hl|hl
  · left
    have hu : (2:ℝ)^center n ≤ (n:ℝ)^3 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by positivity : n^3 ≠ 0)
    have he : center n = m+distance (center n) m := by unfold distance; omega
    rw [he,pow_add] at hu
    exact (mul_le_mul_of_nonneg_left (by linarith only [h,hx] : x ≤ (2:ℝ)^distance (center n) m)
      (by positivity)).trans hu
  right
  have hu : (n:ℝ)^3 < (2:ℝ)^(center n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^3)
  rw [pow_succ (2:ℝ)] at hu
  have he : m = center n+distance (center n) m := by unfold distance; omega
  rw [he,pow_add]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^center n),
    mul_le_mul_of_nonneg_right hu.le hx]

end
end RingGap.Sharp
