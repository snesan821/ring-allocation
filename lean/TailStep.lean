import SumTails

namespace RingGap
noncomputable section
open Finset
variable {n H M : ℕ} [NeZero n] [NeZero H] {K A : ℝ}

theorem rise_sum (hn : 3 ≤ n) (ht : TailBound (start H n) M A)
    (hk : 2 ≤ K) (hK : n*K^2 ≤ (M:ℝ)) (j : ℕ) (hj : j ≤ M) :
    ∑ i, start H n (fun x => slow j x (rise K i x)) ≤
      8/((n:ℝ)*K)* (j*(4*n*A/K)) := by
  have hs := sum_le_sum (s := univ) fun i _ => rise_avg hn i (start H n) hk j
  rw [← mul_sum,sum_comm] at hs
  have hl := sum_le_sum (s := range j) fun i hi =>
    later_charge ht hk hK i ((mem_range.mp hi).le.trans hj)
  rw [sum_const,card_range,nsmul_eq_mul] at hl
  have hp : 0 < K := by linarith
  exact hs.trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem initial_tail (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) (hk : 2 ≤ K) (H : ℕ) [NeZero H]
    (j : ℕ) :
    start H n (tails (2*K))/4 ≤ coupled (start H n) j losses + (j:ℝ)*(2*n^2)/H +
      ε * (∑ i, later (start H n) j (chargeTail K i)) +
      1/(ε*K) * ∑ i, start H n (fun x => slow j x (rise K i x)) := by
  have h := sum_le_sum (s := univ) fun i _ => avg_gain hn i H hk he j
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at h
  have hp : 0 ≤ K := by linarith
  have hs := (start H n).mono fun x => (pair_excess hp x).1
  rw [Avg.scale] at hs
  have hd := excess_shift (n := n) H hp j
  unfold excesses at hs hd
  unfold losses
  simp only [Avg.sum] at hs hd ⊢
  simp only [← div_eq_mul_inv] at h
  linarith only [h,hs,hd]

private theorem price {N t K A : ℝ} (hn : 0 < N) (hk : 0 < K) (ha : 0 ≤ A)
    (hc : 8388608*t ≤ N*K^2) :
    1/1024*(4*N*A/K) + 1/(1/1024*K)*(8/(N*K)*(t*(4*N*A/K))) ≤ N*A/K/128 := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc ha]

theorem per_time (hn : 3 ≤ n) (ht : TailBound (start H n) M A) (ha : 1 ≤ A)
    (hk : 2 ≤ K) (hK : n*K^2 ≤ (M:ℝ)) (j : ℕ)
    (hc : 8388608*(j:ℝ) ≤ n*K^2) :
    start H n (tails (2*K))/4 ≤ coupled (start H n) j losses + (M:ℝ)*(2*n^2)/H +
      n*A/K/128 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hk' : 0 < K := by linarith
  have hj : j ≤ M := by
    have h : (j:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast h
  have hs := initial_tail hn (show (0:ℝ) < 1/1024 by norm_num) hk H j
  have hu := rise_sum hn ht hk hK j hj
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/(1/1024*K) by positivity)
  have hd : (j:ℝ)*(2*n^2)/H ≤ (M:ℝ)*(2*n^2)/H :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity))
      (by positivity)
  linarith only [hs,hd,hb,later_charge ht hk hK j hj,
    price hn' hk' (by linarith : 0 ≤ A) hc]

end
end RingGap
