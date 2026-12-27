import CapLimit

namespace RingGap.Fit
noncomputable section
set_option exponentiation.threshold 900
variable {n R : ℕ} [NeZero n] {μ : Weights (State n)} {K t : ℝ}

def decay := 1 - bonus/20

theorem decay_bounds : (1:ℝ)/2 ≤ decay ∧ decay < 1 := by norm_num [decay,bonus]

theorem decay_pos : 0 < decay := by linarith only [decay_bounds.1]

theorem decay_lower {j : ℕ} (h : (2:ℝ)^j ≤ t) : 1 ≤ decay^j * t^2 := by
  have hh := one_le_pow₀ (n := j) (show 1 ≤ decay*2 by linarith only [decay_bounds.1])
  rw [mul_pow] at hh
  have ht := (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)).trans h
  exact hh.trans (mul_le_mul_of_nonneg_left (h.trans (by nlinarith only [ht]))
    (pow_nonneg decay_pos.le _))

theorem next_cap (K : ℝ) (m : ℕ) : dyad (K/jump) (m+37) = 2*dyad K m := by
  rw [dyad,dyad,pow_add,jump]
  ring

theorem absorb {v u z : ℝ} (hz : 0 ≤ z) (hv : v ≤ 2*z)
    (hu : (2+bonus)*u ≤ (1+bonus/4)*v + bonus*4*(z/12)) :
    u ≤ decay*z := by
  unfold decay bonus at *
  linarith only [hz,hv,hu]

theorem iterate (s : Invariant μ) (hn : 3 ≤ n) (ht : 1 ≤ t)
    (j J m L : ℕ) (hL : m+37*j+1 ≤ L)
    (hr : 0 < R) (hR : 2^j*R ≤ 4^J) (hn' : 7*(2^j*R) < n)
    (ht' : 7*((2:ℝ)^j*R) ≤ t)
    (hk : bottom t * jump^J * jump^j ≤ K) (hu : dyad K m * 2^j ≤ top t) :
    μ.mean (reward R K (dyad K m)) ≤ decay^j * (12*L*R*price (top t)) := by
  have hp := zero_le_one.trans ht
  have hj : 1 ≤ jump := by linarith only [jump_ge]
  have h0 : 0 ≤ bottom t * jump^J := by unfold bottom; positivity
  have prep (j R m : ℕ) (K : ℝ) (hr : 0 < R) (hn' : 7*(2^j*R) < n)
      (ht' : 7*((2:ℝ)^j*R) ≤ t) (hk : bottom t * jump^J * jump^j ≤ K)
      (hu : dyad K m * 2^j ≤ top t) : Window n R t K ∧ dyad K m ≤ top t ∧
        bottom t * jump^J ≤ K := by
    have h1 := (le_mul_of_one_le_right h0 (one_le_pow₀ hj)).trans hk
    have h2 := (le_mul_of_one_le_right (show 0 ≤ bottom t by unfold bottom; positivity)
      (one_le_pow₀ hj)).trans h1
    have hk' := h0.trans h1
    have hu' := (le_mul_of_one_le_right (hk'.trans (dyad_lower hk' m))
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num))).trans hu
    have h3 := (le_mul_of_one_le_left (Nat.cast_nonneg R : (0:ℝ) ≤ R)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)))
    have h4 : R ≤ 2^j*R := Nat.le_mul_of_pos_left _ (by positivity)
    have hw : Window n R t K := ⟨hn,by omega,hr,by linarith only [h3,ht'],ht,
      h2,(dyad_lower hk' m).trans hu'⟩
    exact ⟨hw,hu',h1⟩
  induction j generalizing m K R
  all_goals
    obtain ⟨hw,hu',h1⟩ := prep _ _ _ _ hr hn' ht' hk hu
    have h5 := price_large (hw.large.trans hw.hi)
  case zero =>
    rw [pow_zero,one_mul] at hR ⊢
    have he : (m:ℝ)+1 ≤ L := by exact_mod_cast (show m+1 ≤ L by omega)
    refine (terminal s hw m J hu' h1 hR).trans ?_
    have : 0 ≤ price (top t) := by linarith only [h5]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (Nat.cast_nonneg _)) this
  case succ j ih =>
    have h6 : (2:ℝ)^j ≤ t := by
      have he := le_mul_of_one_le_right (show (0:ℝ) ≤ 2^j by positivity) hw.unit
      rw [pow_succ] at ht'
      linarith only [he,ht',show (0:ℝ) ≤ 2^j by positivity]
    have he : 10^650/t^2 ≤ decay^j * price (top t) := by
      have hh := mul_le_mul_of_nonneg_right (decay_lower h6)
        (show 0 ≤ price (top t) by linarith only [h5])
      rw [div_le_iff₀ (by positivity)]
      linarith only [hh,h5]
    have h7 := contract s hw m hu'
    rw [pow_succ,← mul_assoc] at hk
    rw [pow_succ,mul_assoc] at hR hn'
    rw [pow_succ,mul_assoc (2^j : ℝ)] at ht'
    have h8 : dyad (K/jump) (m+37) * 2^j ≤ top t := by
      rw [next_cap]; rw [pow_succ] at hu; linarith only [hu]
    have he' := ih (K := K/jump) (R := 2*R) (m+37) (by omega) (by omega)
      hR hn' (by push_cast; exact ht') ((le_div_iff₀ (by positivity)).mpr hk) h8
    rw [next_cap] at he'
    push_cast at he'
    rw [pow_succ',mul_assoc]
    have hz : 0 ≤ decay^j * (12*L*R*price (top t)) := by
      have := decay_pos
      have : 0 ≤ price (top t) := by linarith only [h5]
      exact mul_nonneg (pow_nonneg decay_pos.le _) (mul_nonneg (by positivity) this)
    refine absorb hz (by linarith only [he']) (h7.trans (add_le_add le_rfl ?_))
    rw [mul_assoc (bonus*4)]
    apply mul_le_mul_of_nonneg_left _ (by have := bonus_pos; positivity)
    have hl : (m:ℝ)+1 ≤ (L:ℝ)*R :=
      le_trans (by exact_mod_cast (show m+1 ≤ L by omega) : (m:ℝ)+1 ≤ L)
        (le_mul_of_one_le_right (by positivity) hw.unit)
    linarith only [mul_le_mul hl he (by positivity) (by positivity)]

end
end RingGap.Fit
