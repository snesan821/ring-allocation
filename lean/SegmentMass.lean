import Segment

namespace RingGap.Fit
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n] {i : Fin n} {r : ℕ} {x : State n} {a B : ℝ}

def vol (i : Fin n) (r : ℕ) (x : State n) := ∑ k ∈ range r, |slope (site i k) x|
def down (i : Fin n) (r : ℕ) (x : State n) := ∑ k ∈ range r, max (slope (site i k) x) 0

theorem down_pos (i : Fin n) (r : ℕ) (x : State n) : 0 ≤ down i r x :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem down_vol (i : Fin n) (r : ℕ) (x : State n) : down i r x ≤ vol i r x :=
  sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)

theorem vol_add (i : Fin n) (r s : ℕ) (x : State n) :
    vol i (r+s) x = vol i r x + vol (site i r) s x := by
  simp only [vol,sum_range_add,site_add]

theorem radius_upper (hn : 3 ≤ n) (ha : 0 < a) (hr : r < n) (x : State n) :
    radius hn (segment i r) ha x ≤ √r * down i r x := by
  obtain ⟨w,hw⟩ := exists_certificate hn (segment i r) ha x
  let D := radius hn (segment i r) ha x
  have hp : 0 ≤ D := sqrt_nonneg _
  rcases hp.eq_or_lt with h|h
  · change D ≤ _
    rw [← h]
    exact mul_nonneg (by positivity) (down_pos _ _ _)
  let f := fun j => w j * (residual w j - residual w (j+1))
  have he : D^2 = ∑ j ∈ segment i r, f j := by
    rw [sum_subset (subset_univ (segment i r)) (f := f) (by
      intro j _ hj; simp [f,hw.off _ hj])]
    unfold D
    rw [radius_sq hn ha hw]
    simpa [err,sq,f] using parts w (residual w)
  have step (j) : f j ≤ √r*D * max (slope j x) 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (dual_bound hn ha hr hw j)
      (le_max_right _ _))
    rcases (hw.pos j).eq_or_lt with hj|hj
    · simp [f,← hj]
    have he' := hw.active j hj
    unfold fitted at he'
    exact mul_le_mul_of_nonneg_left (le_trans (by unfold slope; linarith)
      (le_max_left (slope j x) 0)) hj.le
  rw [segment,sum_image (inject i hr.le)] at he
  have hs := sum_le_sum (s := range r) fun k _ => step (site i k)
  rw [← mul_sum,← he] at hs
  apply le_of_mul_le_mul_left _ h
  change D * D ≤ D * (√r * down i r x)
  unfold down
  linarith only [hs]

theorem flat_radius (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) :
    radius hn E ha 0 = 0 := by
  have hw : Certificate E a 0 0 := by
    refine ⟨fun _ => le_rfl,fun _ _ => rfl,fun j _ => ?_,fun j hj => ?_⟩
    · simpa [fitted,residual,load] using ha.le
    · exact (lt_irrefl 0 hj).elim
  simp [radius,energy_eq hn ha hw,err,residual]

theorem flat_raw (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (hb : 0 ≤ B) :
    raw hn E ha B 0 = 0 := by simp [raw,flat_radius,plus,hb]

theorem flat_cut (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (hb : 0 ≤ B) :
    cut hn E ha B 0 = 0 := by simp [cut,flat_raw hn E ha hb]

end
end RingGap.Fit
