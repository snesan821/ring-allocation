import Statement

/-! Orthogonal averaging on the classes of a map, including empty classes. -/
namespace RingGap
noncomputable section
open Finset
variable {I V : Type} [Fintype I] [DecidableEq V]
  (p : I → V) (f : I → ℝ)

def cell (v : V) := univ.filter fun i => p i = v
def mean (v : V) : ℝ := (∑ i ∈ cell p v, f i) / (cell p v).card
def proj (i : I) := mean p f (p i)

@[simp] theorem mem_cell {v : V} {i : I} : i ∈ cell p v ↔ p i = v := by
  simp [cell]

theorem cell_sum (v : V) : (∑ i ∈ cell p v, f i) = (cell p v).card * mean p f v := by
  unfold mean
  by_cases h : (cell p v).card = 0
  · simp [card_eq_zero.mp h]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

variable [Fintype V]

theorem fiber_sum (g : I → ℝ) : ∑ v, ∑ i ∈ cell p v, g i = ∑ i, g i :=
  sum_fiberwise univ p g

theorem sum_proj_mul (a : V → ℝ) :
    ∑ i, proj p f i * a (p i) = ∑ i, f i * a (p i) := by
  rw [← fiber_sum p, ← fiber_sum p (fun i => f i * a (p i))]
  refine sum_congr rfl fun v _ => ?_
  have splitSum (g : I → ℝ) :
      ∑ i ∈ cell p v, g i * a (p i) = (∑ i ∈ cell p v, g i) * a v := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_cell p).mp hi]
  rw [splitSum, splitSum, cell_sum p f]
  have : (∑ i ∈ cell p v, proj p f i) = ∑ _i ∈ cell p v, mean p f v :=
    sum_congr rfl fun i hi => by rw [proj, (mem_cell p).mp hi]
  rw [this, sum_const, nsmul_eq_mul]

@[simp] theorem sum_proj : ∑ i, proj p f i = ∑ i, f i := by
  simpa using sum_proj_mul p f (fun _ => 1)

theorem proj_dual (g : I → ℝ) : ∑ i, proj p f i * g i = ∑ i, f i * proj p g i := by
  refine Eq.trans ?_ (sum_proj_mul p f (mean p g))
  change _ = ∑ i, proj p f i * proj p g i
  simp_rw [mul_comm (proj p f _)]
  exact (sum_proj_mul p g (mean p f)).symm

omit [Fintype V] in
theorem proj_nonneg (hf : ∀ i, 0 ≤ f i) (i : I) : 0 ≤ proj p f i :=
  div_nonneg (sum_nonneg fun j _ => hf j) (Nat.cast_nonneg _)

omit [Fintype V] in
theorem sum_proj_rows {J : Type} [Fintype J] (b : J → I → ℝ)
    (h : ∀ i, ∑ j, b j i = 1) (i : I) : ∑ j, proj p (b j) i = 1 := by
  simp only [proj, mean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [h, sum_const, nsmul_eq_mul, mul_one]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
    (card_pos.mpr ⟨i, (mem_cell p).mpr rfl⟩).ne')

def energy (u : ℝ) (g : I → ℝ) := ∑ i, (g i - u)^2

theorem decomp (u : ℝ) :
    energy u f - energy u (proj p f) = ∑ i, (f i - proj p f i)^2 := by
  have h := sum_proj_mul p f (fun v => mean p f v - u)
  change (∑ i, proj p f i * (proj p f i - u)) = ∑ i, f i * (proj p f i - u) at h
  unfold energy
  rw [← sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = 2 * ((∑ i, f i * (proj p f i - u)) - ∑ i, proj p f i * (proj p f i - u)) := by
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h, sub_self, mul_zero]

theorem energy_mono (u : ℝ) : energy u (proj p f) ≤ energy u f :=
  sub_nonneg.mp (by rw [decomp]; exact sum_nonneg fun _ _ => sq_nonneg _)

end
end RingGap
