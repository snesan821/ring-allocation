import TwoFits

namespace RingGap.Fit
noncomputable section
open Finset Real RingGap.Small
variable {n H R : ℕ} [NeZero n] [NeZero H] {a B : ℝ} {x : State n} {i : Fin n}

def heavy (i : Fin n) (r : ℕ) (K : ℝ) (x : State n) : ℝ := if K ≤ vol i r x then 1 else 0

def wide (i : Fin n) (R : ℕ) (a : ℝ) := heavy i (7*R) (R*a/8)

theorem heavy_unit (i : Fin n) (r : ℕ) (K : ℝ) (x : State n) :
    0 ≤ heavy i r K x ∧ heavy i r K x ≤ 1 := by unfold heavy; split <;> norm_num

theorem cover_band (h : Regime n R a) {r : ℕ} (hr : r ≤ 7*R)
    (hb : size R a ≤ B) {j : Fin n} (hv : vol j r x ≤ vol i (7*R) x) :
    band h.ring (segment j r) h.pos B x ≤ wide i R a x := by
  unfold band
  split
  next hl =>
    have h1 : √r ≤ 4*√R := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
      linarith only [show (r:ℝ) ≤ 7*R by exact_mod_cast hr,h.one]
    have hd := (hl.trans (radius_upper h.ring h.pos (hr.trans_lt h.room) _)).trans
      (mul_le_mul h1 ((down_vol _ _ _).trans hv) (down_pos _ _ _) (by positivity))
    have he : R*a/8 ≤ vol i (7*R) x := by
      apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by linarith only [h.one] : 0 < (R:ℝ)))
      unfold size at hb
      linarith only [hb,hd]
    rw [wide,heavy,ite_eq_left he]
  exact (heavy_unit _ _ _ _).1

theorem cover_inner (h : Regime n R a) (i : Fin n) (x : State n) :
    band h.ring (inner i R) h.pos (10^6*size R a) x ≤ wide i R a x := by
  refine cover_band h (r := 5*R) (by omega) (by linarith only [h.big]) ?_
  rw [show 7*R = R+(5*R+R) by omega,vol_add,vol_add]
  have hp (j : Fin n) : 0 ≤ vol j R x := (down_pos _ _ _).trans (down_vol _ _ _)
  linarith only [hp i,hp (site (site i R) (5*R))]

theorem sensor_unit (h : Regime n R a) (i : Fin n) (x : State n) :
    0 ≤ sensor h i x ∧ sensor h i x ≤ wide i R a x ∧ sensor h i x ≤ 1 := by
  obtain ⟨p,q,u⟩ := cut_unit h.ring (inner i R) h.pos h.bigger x
  exact ⟨p,q.trans (cover_inner h i x),q.trans u⟩

theorem sensor_step (h : Regime n R a) (i : Fin n) (x : State n) (v : Fin n) :
    |sensor h i (addJob x v) - sensor h i x| ≤ (2/a)*wide i R a x := by
  have ht : 1 ≤ √R := by simpa using sqrt_le_sqrt h.one
  have hl : a ≤ size R a := (le_mul_of_one_le_left h.pos.le h.one).trans
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h.pos.le) ht)
  exact (cut_slope h.ring (inner i R) h.pos h.bigger x v).trans
    (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) h.pos (by linarith only [hl,h.big]))
      (cover_inner h i x) (band_pos _ _ _ _ _) (div_nonneg (by norm_num) h.pos.le))

theorem sensor_drift (h : Regime n R a) (i : Fin n) (x : State n) :
    gen (sensor h i) x ≤ (40/(R*a)^2)*wide i R a x := by
  have ha := h.pos
  have hr : 0 < (R:ℝ) := by linarith only [h.one]
  refine (cut_drift h.ring (inner i R) h.pos h.bigger x).trans
    (mul_le_mul ?_ (cover_inner h i x) (band_pos _ _ _ _ _) (by positivity))
  have hl := segment_size (site i R) (5*R)
  push_cast at hl
  have hp : 0 < 10^6*size R a := by linarith only [h.bigger]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,size,mul_pow,mul_pow,
    sq_sqrt (Nat.cast_nonneg _)]
  unfold inner
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (R*a)),
    mul_pos hr (sq_pos_of_pos (mul_pos hr ha))]

end
end RingGap.Fit
