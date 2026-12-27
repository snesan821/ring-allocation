import FitDeficits

namespace RingGap.Fit
noncomputable section
open Finset RingGap.Small
variable {n R H : ℕ} [NeZero n] [NeZero H] {a e : ℝ}

def low (b : ℝ) (j : Fin n) (x : State n) := if slope j x ≤ b then (1:ℝ) else 0

theorem low_cost (j : Fin n) (b : ℝ) (x : State n) :
    low b j x ≤ markSmall b j x + deficit x j := by
  have hv : 0 ≤ markSmall b j x := by unfold markSmall; split <;> norm_num
  have hp := deficit_nonneg x j
  unfold low
  split
  next hs =>
    rcases lt_or_ge (slope j x) 0 with h|h
    · have he : x j < x (j+1) := by simpa [slope,load] using h
      rw [deficit,pref,ite_eq_left he]
      linarith
    have he : ((RingGap.Small.diff j x).natAbs:ℝ) = slope j x := by
      simpa [RingGap.Small.diff,slope,load] using abs_of_nonneg h
    rw [markSmall,ite_eq_left (he.trans_le hs)]
    linarith
  exact add_nonneg hv hp

theorem low_point (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (i j : Fin n) (x : State n) :
    let U := sensor h i
    let C := ceilingCost (e*a) e
    U x * low (e*a) j x + C * gen U x - gen (tested (e*a) e j U) x ≤
      (2*C*(40/(R*a)^2) + 25*e)*wide i R a x + (2*(e*a))*(U x*nearby j x) := by
  intro U C
  obtain ⟨hp,hu,_⟩ := sensor_unit h i x
  have hc : 0 ≤ C := by unfold C ceilingCost; have := h.pos; positivity
  have ht := local_bound h.ring hb he he' j x U hp (sensor_step h i x)
  have ht' : |gen U x| + gen U x ≤ 2*((40/(R*a)^2)*wide i R a x) := by
    have hh : gen U x ≤ _ := sensor_drift h i x
    have hw := (heavy_unit i (7*R) (R*a/8) x).1
    unfold wide at *
    rcases abs_choice (gen U x) with hh1|hh1 <;> linarith only [hh,hh1,
      mul_nonneg (show 0 ≤ 40/((R:ℝ)*a)^2 by positivity) hw]
  have hn : 2*deficit x j ≤ nearby j x := by
    unfold nearby
    linarith only [deficit_nonneg x (j-1),deficit_nonneg x (j+1)]
  have hn' : 0 ≤ nearby j x := by linarith only [hn,deficit_nonneg x j]
  have h1 := mul_le_mul_of_nonneg_left hn hp
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg hp hn')
  have heq : e*a*(2/a) = 2*e := by have := h.pos; field_simp
  have hl := mul_le_mul_of_nonneg_left (low_cost j (e*a) x) hp
  have hh := mul_le_mul_of_nonneg_left ht' hc
  have hu' := mul_le_mul_of_nonneg_left hu he.le
  unfold U C at *
  linarith only [h1,h2,mul_nonneg hp hn',hl,ht,hh,hu',congrArg (fun z => z*wide i R a x) heq]

omit [NeZero n] in
theorem probe_price (h : Regime n R a) (he : 0 < e) :
    2*ceilingCost (e*a) e*(40/(R*a)^2) + 25*e ≤ 1000*e := by
  have ha := h.pos
  have hr : 0 < (R:ℝ) := by linarith only [h.one]
  have ht : a^2 ≤ ((R:ℝ)*a)^2 := pow_le_pow_left₀ ha.le
    (le_mul_of_one_le_left ha.le h.one) 2
  have hu : ceilingCost (e*a) e ≤ 12*e*a^2 := by
    unfold ceilingCost
    field_simp
    linarith only [h.steep]
  rw [← mul_div_assoc,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left ht he.le,mul_nonneg he.le (sq_nonneg a)]

theorem probe_mean (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (i j : Fin n) :
    start H n (fun x => sensor h i x * low (e*a) j x) ≤
      1000*e*start H n (wide i R a) +
      (2*(e*a))*start H n (fun x => sensor h i x*nearby j x) := by
  let U := sensor h i
  let C := ceilingCost (e*a) e
  let G := tested (e*a) e j U
  let F := fun x => C*U x - G x
  have hf (x) : 0 ≤ F x := sub_nonneg.mpr (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (bounds hb he _).2 (sensor_unit h i x).1)
  have hz : F 0 = 0 := by
    have h0 : U 0 = 0 := flat_cut _ _ _ (by linarith only [h.bigger])
    simp [F,G,tested,h0]
  have eq (x) : n * (P F x - F x) = C*gen U x - gen G x := by
    simp only [F,gen,P_eq,Avg.sub,Avg.scale]
    ring
  have hv := Valley.positive_drift (H := H) F hf hz
  simp only [eq,Avg.sub,Avg.scale] at hv
  have ht := (start H n).mono fun x => low_point h he he' hb i j x
  simp only [Avg.sub,Avg.add,Avg.scale] at ht
  have hw : 0 ≤ start H n (wide i R a) := Avg.ge _ fun _ => (heavy_unit _ _ _ _).1
  unfold G C U at hv
  linarith only [hv,ht,mul_le_mul_of_nonneg_right (probe_price h he) hw]

end
end RingGap.Fit
