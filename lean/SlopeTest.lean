import Rates

/-! A bounded test of an integer slope. The first differences rise by one,
then fall by at most e, then vanish. -/
namespace RingGap.Small
noncomputable section
open Finset
variable {b e : ℝ}

def step (b e : ℝ) (j : ℕ) : ℝ := max 0 (min (j + 1/2 : ℝ) (3*b - e*j))

def probe (b e : ℝ) (z : ℤ) : ℝ := ∑ j ∈ range z.natAbs, step b e j

def ceilingCost (b e : ℝ) := 3*b*(3*b/e+1)

theorem step_bounds (hb : 4 ≤ b) (he : 0 < e) (j : ℕ) :
    0 ≤ step b e j ∧ step b e j ≤ 3*b :=
  ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans
    (sub_le_self _ (by positivity)))⟩

theorem bounds (hb : 4 ≤ b) (he : 0 < e) (z : ℤ) :
    0 ≤ probe b e z ∧ probe b e z ≤ ceilingCost b e := by
  refine ⟨sum_nonneg fun j _ => (step_bounds hb he j).1, ?_⟩
  have hp : 0 < b := by linarith
  have h (k : ℕ) : (∑ j ∈ range k, step b e j) ≤ 3*b * min (k : ℝ) (3*b/e+1) := by
    induction k with
    | zero => simp [min_eq_left (show (0:ℝ) ≤ 3*b/e+1 by positivity)]
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      by_cases hk : (k:ℝ) ≤ 3*b/e
      · rw [min_eq_left (by linarith)] at ih ⊢
        linarith [(step_bounds hb he k).2]
      · have h0 : step b e k = 0 := by
          rw [step,max_eq_left]
          exact (min_le_right _ _).trans (by linarith [(div_lt_iff₀ he).mp (not_le.mp hk)])
        rw [h0,add_zero]
        exact ih.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ (by linarith)) (by positivity))
  exact (h z.natAbs).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

theorem lipschitz (hb : 4 ≤ b) (he : 0 < e) {u v : ℤ} (h : u = v+1 ∨ u = v-1) :
    |probe b e u - probe b e v| ≤ 3*b := by
  unfold probe
  rcases (show u.natAbs = v.natAbs+1 ∨ v.natAbs = u.natAbs+1 by omega) with h'|h'
  · rw [h',sum_range_succ,add_sub_cancel_left,abs_of_nonneg (step_bounds hb he _).1]
    exact (step_bounds hb he _).2
  · rw [abs_sub_comm,h',sum_range_succ,add_sub_cancel_left,abs_of_nonneg (step_bounds hb he _).1]
    exact (step_bounds hb he _).2

private theorem rising (hb : 4 ≤ b) (he' : e ≤ 1)
    (k : ℕ) (hk : (k:ℝ) ≤ b) : step b e k = k + 1/2 := by
  have h := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) k)
  rw [step,min_eq_left (by linarith),max_eq_right (by positivity)]

theorem curvature (hb : 4 ≤ b) (he : 0 < e) (he' : e ≤ 1) (z : ℤ) :
    (if (z.natAbs:ℝ) ≤ b then 1 else 0) - e ≤
      (probe b e (z+1) - probe b e z) + (probe b e (z-1) - probe b e z) := by
  unfold probe
  by_cases hz : z = 0
  · subst z
    norm_num [rising hb he' 0 (by simpa using (show (0:ℝ) ≤ b by linarith)),
      show (0:ℝ) ≤ b by linarith]
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show z.natAbs ≠ 0 by omega)
  have hx : (if ((k+1:ℕ):ℝ) ≤ b then 1 else 0) - e ≤ step b e (k+1) - step b e k := by
    split
    next hc =>
      rw [rising hb he' _ hc,rising hb he' k (by push_cast at hc; linarith)]
      push_cast
      linarith
    · unfold step
      push_cast
      rcases max_choice 0 (min ((k:ℝ)+1/2) (3*b-e*k)) with h|h
      · rw [h]
        linarith [le_max_left (0:ℝ) (min ((k:ℝ)+1+1/2) (3*b-e*(k+1)))]
      · rw [h]
        rw [le_sub_iff_add_le]
        apply le_trans _ (le_max_right _ _)
        exact le_min (by linarith [min_le_left ((k:ℝ)+1/2) (3*b-e*k)])
          (by linarith [min_le_right ((k:ℝ)+1/2) (3*b-e*k)])
  rw [hk]
  rcases lt_or_gt_of_ne hz with h|h
  · rw [show (z+1).natAbs = k by omega,show (z-1).natAbs = k+1+1 by omega,
      sum_range_succ _ (k+1),sum_range_succ _ k]
    linarith only [hx]
  · rw [show (z-1).natAbs = k by omega,show (z+1).natAbs = k+1+1 by omega,
      sum_range_succ _ (k+1),sum_range_succ _ k]
    linarith only [hx]

end
end RingGap.Small
