import CapBudget

namespace RingGap.Fit
noncomputable section
open Finset Filter Topology
set_option exponentiation.threshold 900
variable {n R H : ℕ} [NeZero n] [NeZero H] {K t : ℝ}

theorem reward_turn (R : ℕ) (K B : ℝ) :
    start H n (fun x => cap K B (vol (site 0 R) R x)^2) = start H n (reward R K B) := by
  rw [← start_rotate (H := H) (site 0 R) (reward R K B)]
  simp only [reward,vol_turn,zero_add]

theorem gain (hr : 0 < R) (hk : 0 < K) (m : ℕ) :
    (2+bonus)*start H n (reward R K (dyad K m)) ≤
      start H n (reward (2*R) (K/jump) (2*dyad K m)) +
      (bonus*4) * ∑ j ∈ range (m+1), dyad K j^2 *
        start H n (isolated R (threshold R (dyad K j)) eps) := by
  let B := dyad K m
  have hb : 0 ≤ B := hk.le.trans (dyad_lower hk.le m)
  have each (x : State n) : (1+bonus)*reward R K B x +
      cap K B (vol (site 0 R) R x)^2 ≤ reward (2*R) (K/jump) (2*B) x +
      bonus*(4*∑ j ∈ range (m+1), dyad K j^2 * isolated R (threshold R (dyad K j)) eps x) := by
    rw [reward,reward,two_mul R,vol_add]
    exact (cap_boost hk.le hb (vol_pos _ _ x) (vol_pos _ _ _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (miss_cover hr hk m x) bonus_pos.le))
  have ht := (start H n).mono each
  simp only [Avg.add,Avg.scale,Avg.sum,reward_turn] at ht
  unfold B at ht
  linarith only [ht]

theorem payment (hr : 0 < R) (hk : 0 < K) (m : ℕ) :
    (∑ j ∈ range (m+1), dyad K j^2 *
      start H n (heavy 0 R (R*threshold R (dyad K j)/64))) ≤
      (2*jump^2)*start H n (reward (2*R) (K/jump) (2*dyad K m)) := by
  have ht := (start H n).mono (pay_heavy hr hk m)
  simpa only [Avg.sum,Avg.scale] using ht

theorem pay_one (h : Window n R t K) (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    K^2*start H n (isolated R (threshold R K) eps) ≤
      56000*eps*(K^2*start H n (heavy 0 R (R*threshold R K/64))) + 10^650/t^2 := by
  obtain ⟨a,he,hg,hb,ha⟩ := h.parameters
  have heq : threshold R K = a := by
    rw [threshold,div_eq_iff (by have := h.length; positivity)]
    linarith only [he]
  rw [heq]
  have ht := finite_neighbor hg (by norm_num [eps] : 0 < eps) (by norm_num [eps])
    hb h.one h.space ha hH
  have hp : 0 ≤ K^2*eps*a*errorRate R t :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num [eps])) hg.pos.le)
      (error_nonneg _ _)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg K),h.rare he,hp]

theorem finite_contract (h : Window n R t K) (m : ℕ) (hh : dyad K m ≤ top t)
    (hH : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    (2+bonus)*start H n (reward R K (dyad K m)) ≤
      (1+bonus/4)*start H n (reward (2*R) (K/jump) (2*dyad K m)) +
      (bonus*4)*((m:ℝ)+1)*(10^650/t^2) := by
  have hk : 0 < K := by linarith only [h.large]
  have ht (j) (hj : j ∈ range (m+1)) : Window n R t (dyad K j) :=
    {h with lo := h.lo.trans (dyad_lower hk.le j)
            hi := (dyad_mono hk.le (Nat.le_of_lt_succ (mem_range.mp hj))).trans hh}
  have hp := sum_le_sum (s := range (m+1)) fun j hj => pay_one (ht j hj) hH
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hp
  have he := payment (n := n) (H := H) h.length hk m
  have hu := gain (n := n) (H := H) h.length hk m
  have hz : 0 ≤ start H n (reward (2*R) (K/jump) (2*dyad K m)) :=
    Avg.ge _ fun _ => sq_nonneg _
  unfold eps bonus jump at *
  linarith only [hp,he,hu,hz]

end
end RingGap.Fit
