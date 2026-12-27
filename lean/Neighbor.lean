import Spreading

namespace RingGap.Fit
noncomputable section
open Finset Filter Topology
open scoped Fin.NatCast
variable {n R H : ℕ} [NeZero n] [NeZero H] {a e t : ℝ}

theorem vol_shift (i : Fin n) (R : ℕ) (x : State n) (c : ℤ) :
    vol i R (shift x c) = vol i R x := by simp [vol,slope,load,shift]

theorem heavy_test (i : Fin n) (R : ℕ) (K : ℝ) : Test 1 (heavy i R K) := by
  refine ⟨fun _ => (heavy_unit _ _ _ _).1,fun _ => (heavy_unit _ _ _ _).2,fun x c => ?_⟩
  change heavy i R K (shift x c) = _
  rw [heavy,heavy,vol_shift]

theorem isolated_test (R : ℕ) (a e : ℝ) : Test 1 (isolated (n := n) R a e) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x c => ?_⟩
  · unfold isolated; split <;> norm_num
  · unfold isolated; split <;> norm_num
  · change isolated R a e (shift x c) = _
    rw [isolated,isolated,vol_shift,vol_shift]

def errorRate (R : ℕ) (t : ℝ) := 2*(7*(R:ℝ))^2*Valley.coefficient / t^72

theorem exception_cost (h : Regime n R a) (i : Fin n) (ht : 1 ≤ t)
    (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a)
    (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    start H n (exception i R a) ≤ errorRate R t := by
  have hp : 0 < t := by linarith
  have hv := Valley.finite_bound h.ring i (7*R) ht (by simpa using hr) hH
  push_cast at hv
  refine le_trans ?_ ((le_div_iff₀' (by positivity : 0 < t^72)).mpr hv)
  apply Avg.mono
  intro x
  unfold exception Valley.bad
  split
  next hx =>
    obtain ⟨⟨j,hj,hu⟩,k,hk,hw⟩ := hx
    rw [ite_eq_left (show Valley.opposite i (7*R) (Valley.level t) x from
      ⟨⟨j,hj,ha.trans_lt hu⟩,k,hk,hw.trans_le (neg_le_neg ha)⟩)]
  split <;> norm_num

theorem finite_neighbor (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (ht : 1 ≤ t) (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a)
    (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    start H n (isolated R a e) ≤
      56000*e*start H n (heavy 0 R (R*a/64)) + 450*e*a*errorRate R t := by
  let i : Fin n := -((3*R:ℕ):Fin n)
  have hi : site i (3*R) = 0 := neg_add_cancel _
  exact (spreading h he he' hb i hi).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (exception_cost h i ht hr ha hH) (by have := h.pos; positivity)))

/-- The neighbor estimate, in the original normalized invariant law.
The exponent and constants are explicit in the auxiliary scale t. -/
theorem neighbor {μ : Weights (State n)} (s : Invariant μ)
    (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (ht : 1 ≤ t) (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a) :
    μ.mean (isolated R a e) ≤
      56000*e*μ.mean (heavy 0 R (R*a/64)) + 450*e*a*errorRate R t := by
  refine le_of_tendsto_of_tendsto (empirical_tendsto s (isolated_test _ _ _))
    (((empirical_tendsto s (heavy_test _ _ _)).const_mul _).add_const _) ?_
  filter_upwards [eventually_long n ⌈(n:ℝ)*(t^37)^2⌉₊] with k hk
  exact finite_neighbor h he he' hb ht hr ha hk

end
end RingGap.Fit
