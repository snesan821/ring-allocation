import FitProbe

namespace RingGap.Fit
noncomputable section
open Finset RingGap.Small
variable {n R H : ℕ} [NeZero n] [NeZero H] {a e : ℝ}

def lowCount (i : Fin n) (R : ℕ) (b : ℝ) (x : State n) :=
  ∑ k ∈ range R, low b (site i k) x

theorem nearby_total (h : Regime n R a) (i : Fin n) (x : State n)
    (u : ℕ) (hl : 0 < u) (hr : u+R < 7*R) :
    ∑ k ∈ range R, nearby (site (site i u) k) x ≤ 4*deficits i R x := by
  have each (j : ℕ) (hj : j+R ≤ 7*R) :
      ∑ k ∈ range R, deficit x (site (site i j) k) ≤ deficits i R x := by
    rw [← sum_image (f := deficit x) (inject _ (le_trans (by omega) h.room.le))]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => deficit_nonneg _ _)
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j+k,mem_range.mpr (by have := mem_range.mp hk; omega),site_add _ _ _⟩
  have l (k : ℕ) : site (site i u) k - 1 = site (site i (u-1)) k := by
    rw [← site_add,← site_add,show u+k = u-1+k+1 by omega,site_succ,add_sub_cancel_right]
  have r (k : ℕ) : site (site i u) k + 1 = site (site i (u+1)) k := by
    rw [← site_add,← site_add,show u+1+k = u+k+1 by omega,site_succ]
  simp only [nearby,l,r,sum_add_distrib,← mul_sum]
  linarith only [each (u-1) (by omega),each u (by omega),each (u+1) (by omega)]

theorem low_block (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (i : Fin n) (u : ℕ) (hl : 0 < u) (hr : u+R < 7*R) :
    start H n (fun x => sensor h i x * lowCount (site i u) R (e*a) x) ≤
      2000*R*e*start H n (wide i R a) + 112*R*e*a*start H n (exception i R a) := by
  let E := start H n
  have hc := sum_le_sum (s := range R) fun k _ =>
    probe_mean (H := H) h he he' hb i (site (site i u) k)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← Avg.sum,← Avg.sum] at hc
  simp only [← mul_sum] at hc
  have ht := E.mono fun x => mul_le_mul_of_nonneg_left
    (nearby_total h i x u hl hr) (sensor_unit h i x).1
  have hh : E (fun x => sensor h i x * (4*deficits i R x)) =
      4*E (fun x => sensor h i x * deficits i R x) := by
    rw [← Avg.scale]
    exact E.eq fun _ => by ring
  rw [hh] at ht
  have hw : 0 ≤ E (wide i R a) := Avg.ge _ fun _ => (heavy_unit _ _ _ _).1
  have hp := penalty_mean (H := H) h i
  unfold E at *
  unfold lowCount
  linarith only [hc,mul_le_mul_of_nonneg_left ht (show 0 ≤ e*a by linarith),
    mul_le_mul_of_nonneg_left hp he.le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) he.le) hw]

end
end RingGap.Fit
