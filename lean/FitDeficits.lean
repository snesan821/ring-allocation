import FitSupport
import CutPersistence

namespace RingGap.Fit
noncomputable section
open Finset Real RingGap.Small
variable {n H R : ℕ} [NeZero n] [NeZero H] {a : ℝ} {x : State n} {i : Fin n}

def exception (i : Fin n) (R : ℕ) (a : ℝ) := Valley.bad i (7*R) a

def deficits (i : Fin n) (R : ℕ) (x : State n) := ∑ j ∈ outer i R, deficit x j

theorem deficit_nonneg (x : State n) (j : Fin n) : 0 ≤ deficit x j := (pref_limits _ _).1

theorem deficits_bound (i : Fin n) (R : ℕ) (x : State n) :
    0 ≤ deficits i R x ∧ deficits i R x ≤ 14*R := by
  refine ⟨sum_nonneg fun _ _ => deficit_nonneg _ _,?_⟩
  have h1 : (outer i R).card ≤ 7*R := card_image_le.trans_eq (card_range _)
  have h2 : ((outer i R).card:ℝ) ≤ 7*R := by exact_mod_cast h1
  have ht := sum_le_sum (s := outer i R) fun j _ =>
    show deficit x j ≤ 2 from (pref_limits _ _).2
  rw [sum_const,nsmul_eq_mul] at ht
  unfold deficits
  linarith

theorem penalty_cost (h : Regime n R a) (i : Fin n) (x : State n)
    {w : Field n} (hw : Certificate (outer i R) a x w) :
    sensor h i x * deficits i R x ≤
      2*(weight (size R a) (radius h.ring (outer i R) h.pos x)*activeCost x w) +
      (14*R)*exception i R a x := by
  have hp := active_pos x w
  have hl := (weight_bounds (by linarith only [h.big] : 0 < size R a)
    (show 0 ≤ radius h.ring (outer i R) h.pos x from sqrt_nonneg _)).1
  have hu := sensor_unit h i x
  have he := deficits_bound i R x
  have ht := mul_le_of_le_one_left he.1 hu.2.2
  unfold exception Valley.bad
  split
  · linarith only [ht,he.2,mul_nonneg hl hp]
  next ok =>
    rcases hu.1.eq_or_lt with hz|hz
    · rw [← hz,zero_mul,mul_zero,add_zero]; positivity
    obtain ⟨hr,hc⟩ := activation h ok hz hw
    have hm : deficits i R x ≤ activeCost x w := by
      have hd : deficits i R x = ∑ j ∈ outer i R, if 0 < w j then deficit x j else 0 := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        rw [ite_eq_left (hc k (mem_range.mp hk))]
      rw [hd]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
        split <;> first | exact le_rfl | exact deficit_nonneg _ _
    linarith only [ht,hm,mul_le_mul_of_nonneg_right
      (weight_high (by linarith only [h.big]) hr) hp]

theorem penalty_mean (h : Regime n R a) (i : Fin n) :
    a * start H n (fun x => sensor h i x * deficits i R x) ≤
      112*R*start H n (wide i R a) + 14*R*a*start H n (exception i R a) := by
  let F := raw h.ring (outer i R) h.pos (size R a)
  have ha := h.pos
  have point (x) : a * (sensor h i x * deficits i R x) + 2 * gen F x ≤
      112*R*wide i R a x + 14*R*a*exception i R a x := by
    obtain ⟨w,hw⟩ := exists_certificate h.ring (outer i R) h.pos x
    have hg := raw_drift h.ring h.pos h.big hw
    have hb := cover_band h (i := i) (r := 7*R) (x := x) (j := i) le_rfl le_rfl le_rfl
    have hc : ((touches (outer i R)).card:ℝ) ≤ 14*R := by
      have hs := segment_size i (7*R)
      push_cast at hs
      unfold outer
      linarith
    have hd := mul_le_mul hc hb (band_pos _ _ _ _ _) (by positivity)
    have hpen := penalty_cost h i x hw
    unfold F outer at *
    linarith only [mul_le_mul_of_nonneg_left hpen ha.le,hg,hd]
  have ht := (start H n).mono point
  rw [Avg.add,Avg.add,Avg.scale,Avg.scale,Avg.scale,Avg.scale] at ht
  have hh : 0 ≤ start H n (gen F) := Valley.positive_drift F (fun _ => sq_nonneg _)
    (flat_raw _ _ _ (by linarith only [h.big]))
  linarith only [ht,hh]

end
end RingGap.Fit
