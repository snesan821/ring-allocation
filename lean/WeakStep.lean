import Scales

namespace RingGap.Fit
noncomputable section
open Finset Real
set_option exponentiation.threshold 900
variable {n R : ℕ} [NeZero n] {μ : Weights (State n)} {t M a : ℝ}

theorem price_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : price x ≤ price y := by
  unfold price
  gcongr

theorem price_large {x : ℝ} (h : 1 ≤ x) : 10^700 ≤ price x := by
  unfold price
  linarith only [log_nonneg h]

omit [NeZero n] in
theorem weak_price (h : Window n R t M) (ha : 0 < a) (he : 10^8*(R*a) = M) :
    M^2 * (10^29*R*(2+2*log (R*a))/(eps^2*(R*a)^2)) ≤ R*price M/2 := by
  have hr : 0 < (R:ℝ) := by linarith only [h.unit]
  have hl := log_le_log (show 0 < (R:ℝ)*a by positivity)
    (by linarith only [he,mul_pos hr ha] : (R:ℝ)*a ≤ M)
  have hh := log_nonneg h.large
  unfold price eps
  rw [← he] at hl hh ⊢
  field_simp
  rw [mul_assoc (10^8:ℝ)]
  linarith only [hl,hh]

theorem scaled_weak (s : Invariant μ) (h : Window n R t M) :
    M^2 * prob μ R M ≤
      (1/4)*((M/jump)^2*prob μ R (M/jump)) + R*price M := by
  obtain ⟨a,he,hg,hb,ha⟩ := h.parameters
  have hw := weak s hg (by norm_num [eps] : 0 < eps) (by norm_num [eps]) hb
    h.one h.space ha
  rw [he] at hw
  have hr : 0 < (R:ℝ) := by linarith only [h.unit]
  have hh := mul_le_mul_of_nonneg_left hw (sq_nonneg M)
  have hm := prob_mono μ R (show M/jump ≤ R*a/64 by
    unfold jump
    linarith only [he,h.large])
  have hu : M^2 * (120000*eps*prob μ R (R*a/64)) ≤
      (1/4)*((M/jump)^2*prob μ R (M/jump)) := by
    unfold jump eps at *
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg M),
      mul_nonneg (sq_nonneg M) (prob_unit μ R (R*a/64)).1]
  have hz : 10^650/t^2 ≤ 10^650 := div_le_self (by positivity) (one_le_pow₀ h.one)
  have hp := (price_large h.large).trans (le_mul_of_one_le_left
    (show 0 ≤ price M by linarith only [price_large h.large]) h.unit)
  linarith only [hh,hu,h.rare he,hz,hp,weak_price h hg.pos he]

theorem crude (s : Invariant μ) (h : Window n R t M) :
    M^2 * prob μ R M ≤ (R:ℝ)^2*price M := by
  have hr : 0 < (R:ℝ) := by linarith only [h.unit]
  have hp : 0 < M := by linarith only [h.large]
  let K := M/(2*R)
  have hk : 1 ≤ K := by
    rw [show K = _ from rfl,le_div_iff₀ (by positivity : 0 < (2:ℝ)*R)]
    linarith only [h.mass,h.space,h.one,
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 20) h.one) (zero_le_one.trans h.one)]
  have he : 2*R*K = M := mul_div_cancel₀ _ (by positivity)
  have hl : edgeCost K ≤ price M/4 := by
    have ht := log_le_log (by linarith : 0 < K) (show K ≤ M by
      unfold K; exact div_le_self hp.le (by linarith only [h.unit]))
    unfold edgeCost price
    linarith only [ht,log_nonneg h.large]
  refine le_of_tendsto ((empirical_tendsto s (heavy_test 0 R M)).const_mul (M^2)) ?_
  filter_upwards [eventually_long n ⌈(n:ℝ)*K^2⌉₊] with k hH
  let E := start (k+1) n
  have each (x : State n) : M/2 * heavy 0 R M x ≤
      ∑ j ∈ range R, tail K (slope (site 0 j) x) := by
    unfold heavy
    split
    next h1 =>
      have h2 (j : ℕ) : |slope (site 0 j) x| ≤ K + tail K (slope (site 0 j) x) := by
        unfold tail; split <;> linarith
      have ht := sum_le_sum (s := range R) fun j _ => h2 j
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
      unfold vol at h1
      linarith only [ht,he,h1]
    rw [mul_zero]
    exact sum_nonneg fun _ _ => tail_pos _ _
  have hv := E.mono each
  rw [Avg.scale,Avg.sum] at hv
  have hb := sum_le_sum (s := range R) fun j _ => (edge_tail h.ring hk (site 0 j) hH).trans hl
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at hb
  unfold E at hv
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left hb hr.le,congrArg
      (fun z => z * ∑ j ∈ range R, start (k+1) n (fun x => tail K (slope (site 0 j) x))) he]

end
end RingGap.Fit
