import FitRadius
import SmallDrift

namespace RingGap.Fit
noncomputable section
open Finset Real RingGap.Small
variable {n : ℕ} [NeZero n] {E : Finset (Fin n)} {a B : ℝ} {x : State n} {w : Field n}

def raw (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (B : ℝ) (x : State n) :=
  plus B (radius hn E ha x) ^ 2

def band (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (B : ℝ) (x : State n) : ℝ :=
  if B/2 ≤ radius hn E ha x then 1 else 0

def cut (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (B : ℝ) (x : State n) :=
  min (raw hn E ha B x / B^2) 1

def activeCost (x : State n) (w : Field n) :=
  ∑ i, if 0 < w i then deficit x i else 0

theorem active_pos (x : State n) (w : Field n) : 0 ≤ activeCost x w := by
  apply sum_nonneg
  intro i _
  split
  · exact (pref_limits _ _).1
  · exact le_rfl

theorem band_pos (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (B : ℝ) (x : State n) :
    0 ≤ band hn E ha B x := by unfold band; split <;> norm_num

theorem energy_sq (hn : 3 ≤ n) (E : Finset (Fin n)) (ha : 0 < a) (x : State n) :
    energy hn E ha x = radius hn E ha x ^ 2 := by
  obtain ⟨w,hw⟩ := exists_certificate hn E ha x
  rw [radius_sq hn ha hw,energy_eq hn ha hw]

theorem hit_cost (hn : 3 ≤ n) (x : State n) (S : Finset (Fin n)) :
    n*jobs n (fun j => if pick x j ∈ S then (1:ℝ) else 0) ≤ 2*S.card := by
  have ht := jobs_rate x (fun v => if v ∈ S then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter] at ht
  have h := sum_le_sum (s := S) fun i _ => four_marks hn x i
  rw [sum_const,nsmul_eq_mul] at h
  change ∑ i ∈ S, rate x i ≤ _ at h
  linarith only [ht,h]

theorem raw_drift (hn : 3 ≤ n) (ha : 0 < a) (hb : 2 ≤ B) (hw : Certificate E a x w) :
    gen (raw hn E ha B) x +
      weight B (radius hn E ha x)*a*activeCost x w ≤
      (4*(touches E).card)*band hn E ha B x := by
  let l := weight B (radius hn E ha x)
  let p := band hn E ha B x
  have hp : 0 ≤ p := band_pos _ _ _ _ _
  obtain ⟨hl,hl',_⟩ := weight_bounds (by linarith : 0 < B)
    (show 0 ≤ radius hn E ha x from sqrt_nonneg _)
  have hlp : l ≤ p := by
    unfold p band
    split
    · exact hl'
    next h =>
      have hz : radius hn E ha x - B ≤ 0 := by linarith
      simp [l,weight,plus,hz]
  have step (v : Fin n) : raw hn E ha B (addJob x v) - raw hn E ha B x ≤
      l * (energy hn E ha (addJob x v) - energy hn E ha x) +
        p * (if v ∈ touches E then (1:ℝ) else 0) := by
    by_cases h : v ∈ touches E
    · rw [ite_eq_left h,mul_one,energy_sq,energy_sq hn E ha x]
      exact radius_hinge hb (sqrt_nonneg _) (radius_move hn E ha x v)
    · simp only [raw,radius,energy_eq hn ha (unchanged hw h),energy_eq hn ha hw,
        h,↓reduceIte,sub_self,mul_zero,add_zero,le_refl]
  have h := (jobs n).mono fun j => step (pick x j)
  rw [Avg.sub,Avg.const,Avg.add,Avg.scale,Avg.sub,Avg.const,Avg.scale] at h
  have ht : gen (raw hn E ha B) x ≤ l * gen (energy hn E ha) x + p*(2*(touches E).card) := by
    rw [gen,gen,P_eq,P_eq]
    unfold update
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left (hit_cost hn x (touches E)) hp]
  have hg : gen (energy hn E ha) x ≤ 2*(touches E).card - a*activeCost x w :=
    generator hn ha hw
  change gen (raw hn E ha B) x + l*a*activeCost x w ≤ _*p
  linarith only [ht,mul_le_mul_of_nonneg_left hg (show 0 ≤ l from hl),
    mul_le_mul_of_nonneg_right hlp (Nat.cast_nonneg (α := ℝ) (touches E).card)]

end
end RingGap.Fit
