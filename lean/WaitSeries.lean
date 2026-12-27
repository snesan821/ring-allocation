import ExcessWait

namespace RingGap.Sharp
noncomputable section
open Finset Real
variable {n M : ℕ} [NeZero n] {E : Avg (State n)} {d C b D : ℝ}

theorem series (hn : 3 ≤ n) (hs : Regular E M d C) (hd : 0 < d) (hc : 1 ≤ C)
    (hb : 1 < b) (hb' : b ≤ 3/2) (hb'' : b ≤ (2:ℝ)^d)
    (hD : 0 ≤ D) (hB : 10^7*C*b ≤ (b-1)*D)
    (l k : ℕ) (hl : l+k ≤ M) (j : ℕ) :
    (∑ i ∈ range (k-span n j), after E l (misses (span n j+i+1)))*b^j ≤ D*(n:ℝ)^2 := by
  have hp : 0 < b := by linarith
  let F (m : ℕ) := after E l (misses m)
  have aux (q j : ℕ) (hq : q = k-span n j) :
      (∑ i ∈ range q, F (span n j+i+1))*b^j ≤ D*(n:ℝ)^2 := by
    induction q using Nat.strong_induction_on generalizing j with
    | h q ih =>
      by_cases h : q = 0
      · rw [h,range_zero,sum_empty,zero_mul]; positivity
      let m := span n j
      have hm : 0 < m := by unfold m span; positivity
      have hh := wait_decay hn hs hd hc hb hb' hb'' l j (by omega)
      have first (u : ℕ) (hu : u ≤ 3*m) :
          (∑ i ∈ range u, F (m+i+1))*b^j ≤ 6000000*(n:ℝ)^2*C := by
        have he := sum_le_sum (s := range u) fun i _ => (after E l).mono
          (misses_anti (n := n) (show m ≤ m+i+1 by omega))
        rw [sum_const,card_range,nsmul_eq_mul] at he
        have ht := he.trans (mul_le_mul_of_nonneg_right
          (show (u:ℝ) ≤ 3*m by exact_mod_cast hu) ((after E l).ge (misses_pos m)))
        unfold F m at *
        linarith only [hh,mul_le_mul_of_nonneg_right ht (pow_pos hp j).le]
      have hu := mul_le_mul_of_nonneg_right hB (sq_nonneg (n:ℝ))
      have hv : 0 ≤ (n:ℝ)^2*C*b := mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hc)) hp.le
      apply le_of_mul_le_mul_right _ hp
      rcases le_or_gt q (3*m) with hq'|hq'
      · linarith only [mul_le_mul_of_nonneg_right (first q hq') hp.le,hu,hv,
          mul_nonneg hD (sq_nonneg (n:ℝ))]
      have ht := ih (q-3*m) (by omega) (j+1) (by rw [span_step]; unfold m at *; omega)
      rw [span_step,pow_succ] at ht
      have he : ∀ i, span n j+(3*m+i)+1 = 4*span n j+i+1 := by unfold m; omega
      rw [show q = 3*m+(q-3*m) by omega,sum_range_add]
      simp_rw [he]
      change _ ≤ _
      have hf := first (3*m) le_rfl
      unfold m at *
      linarith only [mul_le_mul_of_nonneg_right hf hp.le,hu,hv,ht]
  exact aux _ _ rfl

theorem threshold_index {h : ℝ} (hb : 1 < b) (hh : 1 ≤ h) {a : ℕ} (ha : 4 ≤ b^a) :
    ∃ j : ℕ, h ≤ b^j ∧ (4:ℝ)^j ≤ 4*h^a := by
  have he : ∃ j : ℕ, h ≤ b^j := (pow_unbounded_of_one_lt h hb).imp fun _ h => h.le
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hv : Nat.find he with
  | zero => rw [pow_zero]; linarith only [one_le_pow₀ (n := a) hh]
  | succ j =>
    have ht : b^j ≤ h := (lt_of_not_ge (Nat.find_min he (by omega))).le
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (pow_le_pow_left₀ (by norm_num) ha j).trans ?_
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hb.le) _) ht _

end
end RingGap.Sharp
