import BlockCharge
import VarianceScale
import Neighbor

namespace RingGap.Fit
noncomputable section
open Finset Filter Topology Real
variable {n R H m : ℕ} [NeZero n] [NeZero H] {a e t : ℝ}

omit [NeZero n] [NeZero H] in
theorem long_add {M : ℕ} (h : Long n H M) (m : ℕ) : Long n (H+m) M :=
  ⟨by have := h.len; omega,h.debit.trans (by gcongr; omega),h.edge.trans (by gcongr; omega)⟩

theorem error_nonneg (R : ℕ) (t : ℝ) : 0 ≤ errorRate R t := by
  unfold errorRate Valley.coefficient
  positivity

theorem block_time (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (ht : 1 ≤ t) (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a)
    (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊)
    (hm : m ≤ H) (hu : (m:ℝ) ≤ e*n*(R*a)^2) (k : ℕ) (hk : k ≤ m) :
    n*(e*a)*start H n (heavy 0 R (10^8*(R*a))) ≤ 8*coupled (start H n) k losses +
      n*(e*a)*(120000*e*start (H+m) n (heavy 0 R (R*a/64)) + 900*e*a*errorRate R t) := by
  have hp := h.pos
  have hv := per_block h 0 he he' hb hm k hk hu
  have hh := mul_le_mul_of_nonneg_left (full_cost (H := H) h 0) (show 0 ≤ n*(e*a) by positivity)
  have hc := exception_cost h 0 ht hr ha hH
  have hc' := exception_cost h 0 ht hr ha (long_add hH m)
  have hz := error_nonneg R t
  have aux : 2*start H n (exception 0 R a) + 896*e*a*start (H+m) n (exception 0 R a) ≤
      900*e*a*errorRate R t := by
    linarith only [hc,hz,mul_le_mul_of_nonneg_left hc' (show 0 ≤ e*a by positivity),
      mul_le_mul_of_nonneg_right hb hz]
  have hv2 := mul_le_mul_of_nonneg_left aux (show 0 ≤ n*(e*a) by positivity)
  have hh1 := add_le_add (add_le_add hh hv2) (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 8 by norm_num))
  ring_nf at hh1 ⊢
  linarith only [hh1]

private theorem cancel_time {N K R a e m p A L : ℝ}
    (hn : 0 < N) (hk : 0 < K) (ha : 0 < a) (he : 0 < e) (hl : 0 ≤ L)
    (hx : R*a = K) (hm : e*N*K^2 ≤ 2*m)
    (h : m*(N*(e*a)*p) ≤ 8*(10^27*N^2*K*L) + m*(N*(e*a)*A)) :
    p ≤ A + 10^29*R*L/(e^2*K^2) := by
  rcases le_total p A with h'|h'
  · have hr : 0 < R := by
      by_contra! h0
      linarith only [hx,hk,mul_nonpos_of_nonpos_of_nonneg h0 ha.le]
    exact h'.trans (le_add_of_nonneg_right (by positivity))
  have ht := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ N*(e*a)*(p-A) from mul_nonneg (by positivity) (sub_nonneg.mpr h'))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < N^2*a by positivity)
  linarith only [ht,h,congrArg (fun z => z*(N^2*L)) hx,show 0 ≤ N^2*K*L by positivity]

theorem finite_weak (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (ht : 1 ≤ t) (hr : 7*(R:ℝ) ≤ t) (ha : Valley.level t ≤ a)
    (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) (hL : Long n H ⌈(n:ℝ)*(R*a)^2⌉₊)
    (hl : e*n*(R*a)^2 ≤ 4*m) (hu : ((2*m:ℕ):ℝ) ≤ e*n*(R*a)^2)
    (hk : e*n*(R*a)^2 ≤ n*(R*a)^2) :
    start H n (heavy 0 R (10^8*(R*a))) ≤
      (120000*e*start (H+2*m) n (heavy 0 R (R*a/64)) + 900*e*a*errorRate R t) +
        10^29*R*(2+2*log (R*a))/(e^2*(R*a)^2) := by
  have hm := (Nat.cast_le.mp ((hu.trans hk).trans (Nat.le_ceil _))).trans hL.len
  have hK := one_le_mul_of_one_le_of_one_le h.one (show 1 ≤ a by linarith only [h.steep])
  have h1 := sum_le_sum (s := range (2*m)) fun k hk' =>
    block_time h he he' hb ht hr ha hH hm hu k (mem_range.mp hk').le
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul] at h1
  have hd := disagreement_scale h.ring hK hL (hu.trans hk)
  refine cancel_time (N := n) (m := (2*m:ℕ)) (by exact_mod_cast NeZero.pos n)
    (by linarith only [hK]) h.pos he (by linarith only [log_nonneg hK]) rfl
    (by push_cast; linarith only [hl]) ?_
  linarith only [h1,hd]

end
end RingGap.Fit
