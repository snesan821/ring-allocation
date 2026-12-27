import UsableSlope

namespace RingGap.Sharp
noncomputable section
open Finset Real
variable {n M : ℕ} [NeZero n] {E : Avg (State n)} {d C b : ℝ}

theorem survive_anti (i : Mark n) {u v : ℕ} (h : u ≤ v) (x : State n) :
    survive i v x ≤ survive i u x := by
  induction u generalizing x v with
  | zero => exact (survive_unit _ _ _).2
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [survive,survive]
      split
      · exact le_rfl
      exact Avg.mono _ fun _ => ih (by omega) _

theorem misses_anti {u v : ℕ} (h : u ≤ v) (x : State n) :
    misses v x ≤ misses u x := sum_le_sum fun i _ => survive_anti i h x

theorem Regular.tail (hs : Regular E M d C) (hd : 0 < d)
    {K : ℝ} (hk : 1 ≤ K) (j : ℕ) (hj : j ≤ M) :
    (K*K^d)*after E j (tails K) ≤ n*C := by
  have he (i : Fin n) (x : State n) :
      K*K^d*RingGap.tail K (slope i x) ≤ moment d i x := by
    rw [RingGap.tail,moment]
    split
    next hx =>
      have hp : 0 < |slope i x| := zero_lt_one.trans (hk.trans_lt hx)
      rw [rpow_add hp,rpow_two]
      have ha := mul_le_mul hx.le (rpow_le_rpow (zero_le_one.trans hk) hx.le hd.le)
        (rpow_nonneg (zero_le_one.trans hk) _) hp.le
      linarith only [mul_le_mul_of_nonneg_right ha hp.le]
    rw [mul_zero]; positivity
  unfold tails
  rw [Avg.sum,mul_sum]
  have hh := sum_le_sum (s := univ) fun i _ => ((after E j).mono (he i)).trans (hs j hj i)
  simpa only [Avg.scale,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

def span (n j : ℕ) := 16384*n*4^j

theorem span_step (n j : ℕ) : span n (j+1) = 4*span n j := by
  unfold span; rw [pow_succ]; ring

theorem span_eq (n j : ℕ) : (span n j : ℝ) = n*(128*(2:ℝ)^j)^2 := by
  unfold span
  push_cast
  rw [mul_pow,← pow_mul,mul_comm j, pow_mul]
  ring

omit [NeZero n] in
theorem recurrence {a u v z K w : ℝ} (hk : 0 < K) (hw : 0 < w) (ha : 0 ≤ a)
    (hs : K*v ≤ K/8*u+4*z) (he : a = n*(128*K)^2)
    (ht : K*w*z ≤ n*C) :
    4*a*v*w ≤ (a*u*w)/2 + 262144*(n:ℝ)^2*C := by
  apply le_of_mul_le_mul_left _ hk
  have hh := mul_le_mul_of_nonneg_right hs (mul_nonneg ha hw.le)
  have hl := mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ (n:ℝ)*K by positivity)
  rw [he] at hh ⊢
  linarith only [hh,hl]

theorem wait_decay (hn : 3 ≤ n) (hs : Regular E M d C) (hd : 0 < d) (hc : 1 ≤ C)
    (hb : 1 < b) (hb' : b ≤ 3/2) (hb'' : b ≤ (2:ℝ)^d)
    (l j : ℕ) (hj : l+span n j ≤ M) :
    (span n j:ℝ)*after E l (misses (span n j))*b^j ≤ 2000000*(n:ℝ)^2*C := by
  have hp : 0 < b := by linarith
  induction j with
  | zero =>
    rw [pow_zero,mul_one,span_eq,pow_zero]
    have he := (after E l).le (misses_unit (span n 0))
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hc (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  | succ j ih =>
    rw [span_step] at hj ⊢
    have hl := ih (by omega)
    let m := span n j
    have hk : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have he := split_total hn (after E l) hk (3*m) m (span_eq n j)
    rw [show 3*m+m=4*m by omega,after_compose] at he
    have hu := (after E l).mono (misses_anti (n := n) (show m ≤ 3*m by omega))
    have hq := he.trans (add_le_add
      (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl)
    have ht := hs.tail hd hk (l+3*m) (by unfold m; omega)
    have hw : b^j ≤ ((2:ℝ)^j)^d := by
      rw [← rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),rpow_mul_natCast (by norm_num)]
      exact pow_le_pow_left₀ hp.le hb'' j
    have hz : 0 ≤ after E (l+3*m) (tails (2^j)) :=
      Avg.ge _ fun _ => sum_nonneg fun _ _ => tail_pos _ _
    have hr := recurrence (by positivity) (pow_pos hp j) (Nat.cast_nonneg m) hq (span_eq n j)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hz).trans ht)
    push_cast
    rw [pow_succ]
    have ht' := mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ 4*(m:ℝ)*after E l (misses (4*m))*b^j from mul_nonneg
        (mul_nonneg (by positivity) (Avg.ge _ (misses_pos _))) (by positivity))
    unfold m at *
    linarith only [hr,hl,ht',mul_nonneg (sq_nonneg (n:ℝ)) (zero_le_one.trans hc)]

end
end RingGap.Sharp
