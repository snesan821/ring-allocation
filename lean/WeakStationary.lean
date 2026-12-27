import BlockWeak

namespace RingGap.Fit
noncomputable section
open Filter Topology Real
variable {n R : ℕ} [NeZero n] {μ : Weights (State n)} {a e t : ℝ}

def prob (μ : Weights (State n)) (R : ℕ) (K : ℝ) :=
  μ.mean (heavy 0 R K)

theorem prob_unit (μ : Weights (State n)) (R : ℕ) (K : ℝ) :
    0 ≤ prob μ R K ∧ prob μ R K ≤ 1 :=
  μ.mean_bounds (heavy_test _ _ _).pos (heavy_test _ _ _).bound

theorem prob_mono (μ : Weights (State n)) (R : ℕ) {K L : ℝ} (h : K ≤ L) :
    prob μ R L ≤ prob μ R K := by
  refine (μ.sums (heavy_test 0 R L).pos (heavy_test 0 R L).bound).tsum_le_tsum
    (fun x => mul_le_mul_of_nonneg_left ?_ (μ.pos x))
    (μ.sums (heavy_test 0 R K).pos (heavy_test 0 R K).bound)
  unfold heavy
  split_ifs <;> linarith

theorem weak (s : Invariant μ)
    (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (ht : 1 ≤ t) (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a) :
    prob μ R (10^8*(R*a)) ≤
      (120000*e*prob μ R (R*a/64) + 900*e*a*errorRate R t) +
        10^29*R*(2+2*log (R*a))/(e^2*(R*a)^2) := by
  have hK := one_le_mul_of_one_le_of_one_le h.one (show 1 ≤ a by linarith only [h.steep])
  have hb' : 4 ≤ e*(R*a) := hb.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left h.pos.le h.one) he.le)
  obtain ⟨m,hl,hu,hk⟩ := window_count n _ _ (by exact_mod_cast NeZero.pos n) hK he' hb'
  have hh : Tendsto (fun k => start (k+1+2*m) n (heavy 0 R (R*a/64))) atTop
      (𝓝 (prob μ R (R*a/64))) := by
    have ht := (empirical_tendsto s (heavy_test 0 R (R*a/64))).comp
      (tendsto_add_atTop_nat (2*m))
    simpa only [prob,Function.comp_def,show ∀ k, k+2*m+1 = k+1+2*m from fun _ => by omega] using ht
  refine le_of_tendsto_of_tendsto (empirical_tendsto s (heavy_test _ _ _))
    (((hh.const_mul _).add_const _).add_const _) ?_
  filter_upwards [eventually_long n ⌈(n:ℝ)*(t^37)^2⌉₊,eventually_long n ⌈(n:ℝ)*(R*a)^2⌉₊]
    with k h1 h2
  exact finite_weak h he he' hb ht hr ha h1 h2 hl hu hk

end
end RingGap.Fit
