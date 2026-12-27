import WeakStep

namespace RingGap.Fit
noncomputable section
open Real
set_option exponentiation.threshold 900
variable {n R : ℕ} [NeZero n] {μ : Weights (State n)} {t M : ℝ}

theorem jump_ge : 2 ≤ jump := by norm_num [jump]

omit [NeZero n] in
theorem Window.shrink (h : Window n R t M) (hb : bottom t * jump ≤ M) :
    Window n R t (M/jump) := by
  have hj : 0 < jump := by linarith only [jump_ge]
  exact { h with
    lo := (le_div_iff₀ hj).mpr hb
    hi := (div_le_self (by linarith only [h.large]) (by linarith only [jump_ge])).trans h.hi }

theorem weak_iterate (s : Invariant μ) (h : Window n R t M) (j : ℕ)
    (hj : bottom t * jump^j ≤ M) :
    M^2 * prob μ R M ≤ (2 + R/4^j) * (R*price M) := by
  have hr : 0 < (R:ℝ) := by linarith only [h.unit]
  have hp : 0 ≤ (R:ℝ)*price M := mul_nonneg hr.le (by linarith only [price_large h.large])
  induction j generalizing M with
  | zero =>
    rw [pow_zero,div_one]
    linarith only [crude s h,hp]
  | succ j ih =>
    have hz : 0 < jump := by linarith only [jump_ge]
    rw [pow_succ,← mul_assoc] at hj
    have hb : bottom t * jump ≤ M := by
      have ht : 0 ≤ t := zero_le_one.trans h.one
      exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by unfold bottom; positivity)
          (one_le_pow₀ (by linarith only [jump_ge] : 1 ≤ jump))) hz.le).trans hj
    have hu := h.shrink hb
    have hl := price_mono (show 0 < M/jump by linarith only [hu.large])
      (div_le_self (by linarith only [h.large]) (by linarith only [jump_ge]))
    have hp' : 0 ≤ (R:ℝ)*price (M/jump) :=
      mul_nonneg hr.le (by linarith only [price_large hu.large])
    have ht := (ih hu ((le_div_iff₀ hz).mpr hj) hp').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hr.le) (by positivity))
    rw [pow_succ (4:ℝ),div_mul_eq_div_div]
    linarith only [scaled_weak s h,ht,hp]

/-- The cost is linear in the number of edges, uniformly over ring size. -/
theorem block_bound (s : Invariant μ) (h : Window n R t M) (j : ℕ)
    (hj : bottom t * jump^j ≤ M) (hr : R ≤ 4^j) :
    M^2 * prob μ R M ≤ 3*R*price M := by
  have hp : 0 ≤ price M := by linarith only [price_large h.large]
  have ht : (R:ℝ)/4^j ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
  exact (weak_iterate s h j hj).trans
    (by linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ R*price M by positivity)])

end
end RingGap.Fit
