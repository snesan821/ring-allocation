import FitEnergy

namespace RingGap.Fit
noncomputable section
open Finset
variable {n : ℕ} [NeZero n] {E : Finset (Fin n)} {a : ℝ} {x : State n} {w : Field n}

/-- The deficit is 1 minus the sign. -/
def deficit (x : State n) (i : Fin n) := pref (x i) (x (i+1))

theorem edge_work (hw : Certificate E a x w) (i : Fin n) :
    (residual w i - residual w (i+1))*deficit x i ≤
      -a * (if 0 < w i then deficit x i else 0) := by
  have hp : 0 ≤ deficit x i := (pref_limits _ _).1
  split
  next h =>
    by_cases hgt : x (i+1) < x i
    · simp [deficit,pref,hgt.ne',not_lt.mpr hgt.le]
    have hl : load i x ≤ load (i+1) x := by
      unfold load
      exact_mod_cast (le_of_not_gt hgt)
    have he := hw.active i h
    unfold fitted at he
    exact mul_le_mul_of_nonneg_right (by linarith) hp
  next h =>
    rw [mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg _ hp
    simp only [residual,add_sub_cancel_right]
    linarith [hw.pos (i-1),hw.pos (i+1)]

theorem work (hw : Certificate E a x w) :
    ∑ b : Mark n, residual w (pick x b) ≤
      -a * ∑ i, (if 0 < w i then deficit x i else 0) := by
  have hs : ∑ i, residual w i = 0 := by
    have h : ∑ i, w (i-1) = ∑ i, w i := Equiv.sum_comp (Equiv.subRight (1 : Fin n)) w
    simp [residual,sum_sub_distrib,h]
  have hz : ∑ i, residual w (i+1) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (residual w)).trans hs
  have he (i : Fin n) :
      (∑ b : Bool, residual w (pick x (i,b))) =
      2*residual w (i+1) + (residual w i - residual w (i+1))*deficit x i := by
    rw [Fintype.sum_bool]
    rcases lt_trichotomy (x i) (x (i+1)) with h|h|h
    · simp [pick,deficit,pref,h]; ring
    · simp [pick,deficit,pref,h]; ring
    · simp [pick,deficit,pref,h.ne',not_lt.mpr h.le]; ring
  rw [Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,← mul_sum,hz,mul_zero,zero_add]
  rw [mul_sum]
  exact sum_le_sum fun i _ => edge_work hw i

def energy (hn : 3 ≤ n) (E : Finset (Fin n)) {a : ℝ} (ha : 0 < a) (x : State n) :=
  err (exists_certificate hn E ha x).choose

theorem energy_eq (hn : 3 ≤ n) (ha : 0 < a) (hw : Certificate E a x w) :
    energy hn E ha x = err w := unique_err (exists_certificate hn E ha x).choose_spec hw

/-- Generator drift, including the cost only on vertices incident to the fitted edges. -/
theorem generator (hn : 3 ≤ n) (ha : 0 < a) (hw : Certificate E a x w) :
    n * (P (energy hn E ha) x - energy hn E ha x) ≤
      2 * (touches E).card - a * ∑ i, (if 0 < w i then deficit x i else 0) := by
  let F := energy hn E ha
  let cost := fun i => if i ∈ touches E then (1 : ℝ) else 0
  have step (i : Fin n) : F (addJob x i) - F x ≤ 2*residual w i + cost i := by
    by_cases hi : i ∈ touches E
    · have ht := (increment hw (exists_certificate hn E ha (addJob x i)).choose_spec).2
      simpa [F,cost,hi,energy_eq hn ha hw] using
        (show F (addJob x i) - err w ≤ 2*residual w i + 1 from ht)
    · unfold F
      rw [energy_eq hn ha (unchanged hw hi),energy_eq hn ha hw,outside hw hi]
      simp [cost,hi]
  have hc : (∑ b, cost (pick x b)) ≤ 4*(touches E).card := by
    rw [rate_sum]
    have h (i : Fin n) : rate x i * cost i ≤ 4 * cost i := by
      apply mul_le_mul_of_nonneg_right _ (by unfold cost; split <;> norm_num)
      rw [rate_eq hn]
      linarith only [(pref_limits (x i) (x (i-1))).2,(pref_limits (x i) (x (i+1))).2]
    apply (sum_le_sum (s := univ) fun i _ => h i).trans
    simp [cost,mul_comm]
  have ht := sum_le_sum (s := univ) fun b _ => step (pick x b)
  rw [sum_sub_distrib,sum_const,card_univ,card_mark,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,← mul_sum] at ht
  change (n:ℝ)*(P F x - F x) ≤ _
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hpf : 2*(n:ℝ) * P F x = ∑ b, F (addJob x (pick x b)) := by
    rw [P,mul_div_cancel₀ _ (by positivity)]
  linarith only [ht,hc,hpf,work hw]

end
end RingGap.Fit
