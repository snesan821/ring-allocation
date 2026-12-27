import Rise

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem compare_slope (hn : 3 ≤ n) (i : Mark n) (x y z : State n)
    {K ε : ℝ} (hk : 2 ≤ K) (he : 0 < ε) :
    excess K i x * wins i z ≤ loss i (y,z) + (excess K i x - excess K i y) +
      ε * chargeTail K i y + 1/(ε*K) * rise K i x y := by
  have hs := shortfall K (tilt i x) (tilt i y) ε hk he
  have hw := win_loss hn i y z hk
  have h : (excess K i x - excess K i y)*wins i z ≤ max (excess K i x-excess K i y) 0 := by
    unfold wins
    split
    · rw [mul_one]; exact le_max_left _ _
    · rw [mul_zero]; exact le_max_right _ _
  unfold excess rise chargeTail at *
  unfold tail at *
  rw [tilt_abs] at hs
  linarith only [h,hw,hs]

theorem gain_coupled (hn : 3 ≤ n) (i : Mark n) (p : PairState n)
    {K ε : ℝ} (hk : 2 ≤ K) (he : 0 < ε) (j : ℕ) :
    excess K i p.1 * slow j p.2 (wins i) ≤ evolve splitKernel j p (loss i) +
      (excess K i p.1 - slow j p.1 (excess K i)) +
      ε * slow j p.1 (chargeTail K i) + 1/(ε*K) * slow j p.1 (rise K i p.1) := by
  have h := (evolve splitKernel j p).mono fun q => compare_slope hn i p.1 q.1 q.2 hk he
  rw [Avg.scale,split_right,Avg.add,Avg.add,Avg.add,Avg.sub,Avg.const,
    split_left,Avg.scale,split_left,Avg.scale,split_left] at h
  exact h

theorem avg_gain (hn : 3 ≤ n) (i : Mark n) (H : ℕ) [NeZero H]
    {K ε : ℝ} (hk : 2 ≤ K) (he : 0 < ε) (j : ℕ) :
    start H n (excess K i) / 2 ≤ coupled (start H n) j (loss i) +
      (start H n (excess K i) - later (start H n) j (excess K i)) +
      ε * later (start H n) j (chargeTail K i) +
      1/(ε*K) * start H n (fun x => slow j x (rise K i x)) := by
  let E := start H n
  have h := (independent E).mono fun p => gain_coupled hn i p hk he j
  rw [Avg.add,Avg.add,Avg.add,Avg.sub,Avg.scale,Avg.scale] at h
  have hi (f : State n → ℝ) : independent E (fun p => f p.1) = E f := by
    rw [ind_eq]; simp only [Avg.const]
  have h1 : independent E (fun p => excess K i p.1 * slow j p.2 (wins i)) =
      E (excess K i) * later E j (wins i) := by
    rw [ind_eq]
    simp only [Avg.scale,Avg.right]
    rfl
  rw [h1, hi (excess K i), hi (fun x => slow j x (excess K i)),
    hi (fun x => slow j x (chargeTail K i)),hi (fun x => slow j x (rise K i x))] at h
  apply le_trans _ h
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (win_later H i j) (E.ge fun _ => plus_pos _ _)

end
end RingGap
