import Cells

/-! A crossing erases a difference. A drop at a surviving boundary is
charged to lost variation, even when the two neighbouring cells both move. -/
namespace RingGap
noncomputable section
open Finset
variable {I V : Type} [Fintype I] [DecidableEq V]
  (s : Equiv.Perm I) (p : I → V) (f : I → ℝ)

def diff (i : I) := |f (s i) - f i|
def tv := ∑ i, diff s f i

theorem tv_bound (h : ∀ i, 0 ≤ f i) (m : ∑ i, f i = 1) : tv s f ≤ 2 := by
  calc
    _ ≤ ∑ i, (f (s i) + f i) := sum_le_sum fun i _ => by
        unfold diff
        simpa [abs_of_nonneg (h _)] using abs_sub (f (s i)) (f i)
    _ = 2 := by rw [sum_add_distrib, Equiv.sum_comp s, m]; norm_num

def hit (i : I) := p (s i) = p i

instance (i : I) : Decidable (hit s p i) := inferInstanceAs (Decidable (p (s i) = p i))

def cross (i : I) := if hit s p i then diff s f i ^ 2 else 0

def dropAt (i : I) := if hit s p i then 0 else max (diff s f i - diff s (proj p f) i) 0

theorem hit_zero {i : I} (h : hit s p i) : diff s (proj p f) i = 0 := by
  change p (s i) = p i at h
  simp [diff, proj, h]

theorem dropAt_nonneg (i : I) : 0 ≤ dropAt s p f i := by
  unfold dropAt
  split
  · exact le_rfl
  · exact le_max_right _ _

theorem resident {i : I} (h : ¬hit s p i) :
    diff s f i ≤ diff s (proj p f) i + dropAt s p f i := by
  rw [dropAt, ite_eq_right h]
  linarith [le_max_left (diff s f i - diff s (proj p f) i) 0]

theorem cross_total [Fintype V] (u : ℝ) :
    ∑ i, cross s p f i ≤ 4 * (energy u f - energy u (proj p f)) := by
  let z := fun i => f i - proj p f i
  calc
    _ ≤ ∑ i, (2 * z (s i)^2 + 2 * z i^2) := by
      refine sum_le_sum fun i _ => ?_
      unfold cross
      split
      next h =>
        change p (s i) = p i at h
        simp only [z, proj, h, diff, sq_abs]
        linarith [sq_nonneg (f (s i) + f i - 2 * mean p f (p i))]
      next => positivity
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, decomp,
          Equiv.sum_comp s (fun i => z i ^ 2)]
      dsimp [z]
      ring

-- Each cell pays for the displacements of its two end marks.
def bill (i : I) : ℝ :=
  (if p (s.symm i) = p i then 0 else |f i - proj p f i|) +
  (if hit s p i then -diff s f i else |f i - proj p f i|)

theorem drop_total [Fintype V]
    (budget : ∀ v, ∑ i ∈ cell p v, bill s p f i ≤ 0) :
    ∑ i, dropAt s p f i ≤ tv s f - tv s (proj p f) := by
  let left := fun i => if p (s.symm i) = p i then 0 else |f i - proj p f i|
  let right := fun i => if hit s p i then -diff s f i else |f i - proj p f i|
  have hb : ∑ i, bill s p f i ≤ 0 := by
    rw [← fiber_sum p]
    exact sum_nonpos fun v _ => budget v
  change ∑ i, (left i + right i) ≤ 0 at hb
  rw [sum_add_distrib, ← Equiv.sum_comp s left] at hb
  have point (i : I) : dropAt s p f i ≤
      diff s f i - diff s (proj p f) i + (left (s i) + right i) := by
    simp only [left, right, Equiv.symm_apply_apply, dropAt]
    by_cases h : hit s p i
    · have hh : p i = p (s i) := Eq.symm h
      simp [h, hh, hit_zero s p f h]
    · have hh : p i ≠ p (s i) := Ne.symm h
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right hh]
      apply max_le
      · linarith [abs_nonneg (f (s i) - proj p f (s i)), abs_nonneg (f i - proj p f i)]
      · unfold diff
        rw [abs_sub_comm (f (s i)) (proj p f (s i))]
        linarith [abs_sub_le (proj p f (s i)) (f (s i)) (proj p f i),
          abs_sub_le (f (s i)) (f i) (proj p f i)]
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib] at h
  unfold tv
  linarith

end
end RingGap
