import TailScale

namespace RingGap
noncomputable section
open Finset Real
variable {n H M : ℕ} [NeZero n] [NeZero H]

theorem large_tail (hn : 3 ≤ n) (long : Long n H M)
    {A : ℝ} (ha : 10^32*logT n M ≤ A) (ht : TailBound (start H n) M A)
    (K : ℝ) (hk : 67108864 ≤ K) (hK : n*K^2 ≤ M) :
    2*K*start H n (tails (2*K)) ≤ n*A/2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ha' : 1024 ≤ A := by linarith only [ha,logT_one n M]
  have hp : 0 < K := by linarith
  obtain ⟨m,hlo,hhi,hs⟩ := tail_count hn' hk
  have hm : 2*m ≤ M := by
    have h : 2*(m:ℝ) ≤ M := by linarith only [hhi,hK,Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast h
  have hj (j : ℕ) (h : j ∈ range (2*m)) : 8388608*(j:ℝ) ≤ n*K^2 := by
    have h' : (j:ℝ) ≤ 2*m := by exact_mod_cast (mem_range.mp h).le
    linarith only [hhi,h']
  have hsum := sum_le_sum (s := range (2*m)) fun j h =>
    per_time hn ht (by linarith) (by linarith) hK j (hj j h)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hsum
  have hkm : K ≤ M := hlo.trans (Nat.cast_le.mpr (by omega))
  apply absorb_tail hn' hp ha' hlo (long.small hp.le hkm (le_refl M))
    (tail_scale hn' (Nat.cast_nonneg m) (logT_one n M) ha hs) hsum
  apply (drift_cov H (2*m)).trans
  have hsq : sqM (start H n) - sqM (later (start H n) (2*m)) ≤ 1 := by
    apply (sq_debit _ _).trans
    have hhp := NeZero.pos H
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (long.mono hm).debit
  exact mul_le_mul_of_nonneg_left (add_le_add hsq
    (slow_from_tails hn long.len (by linarith) ht hm)) (by norm_num)

theorem logN_mono {a b : ℕ} [NeZero a] (h : a ≤ b) : logN a ≤ logN b :=
  add_le_add le_rfl (log_le_log (by exact_mod_cast NeZero.pos a) (Nat.cast_le.mpr h))

theorem close (hn : 3 ≤ n) (long : Long n H M) :
    TailBound (start H n) M (10^32*logT n M) := by
  let A := 10^32*logT n M
  have ha : 10^32 ≤ A := by unfold A; linarith only [logT_one n M]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have aux (u : ℕ) (hu : u ≤ M) : TailBound (start H n) u A := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro j hj K hk hK
      have hku : K ≤ (u:ℝ) := by
        nlinarith only [hk,hK,mul_le_mul_of_nonneg_right hn' (sq_nonneg K),sq_nonneg (K-1)]
      have hd := (abs_le.mp (variation_shift H (tails_pos K) (tails_le K) (n := n) j)).2
      have hε := (mul_le_mul_of_nonneg_left hd (show 0 ≤ K by linarith)).trans
        ((long.mono hu).small (by linarith) hku hj)
      have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℝ) by positivity)
      by_cases small : K ≤ 2*67108864
      · have ht := ((start H n).mono (tails_le K)).trans (start_variation H)
        linarith only [hε,ha',hn',hk,mul_le_mul_of_nonneg_left ht (show 0 ≤ K by linarith),
          mul_le_mul_of_nonneg_right small (show (0:ℝ) ≤ n by positivity)]
      have hu' : 2 ≤ u := by
        have : (2:ℝ) ≤ u := by linarith only [small,hku]
        exact_mod_cast this
      have h1 : n*(K/2)^2 ≤ ((u-1:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega),Nat.cast_one]
        linarith only [hK,show (2:ℝ) ≤ u by exact_mod_cast hu']
      have h2 : 10^32*logT n (u-1) ≤ A :=
        mul_le_mul_of_nonneg_left (logT_mono n (by omega : u-1 ≤ M)) (by norm_num)
      have ht := large_tail hn (long.mono (by omega : u-1 ≤ M)) h2 (ih _ (by omega) (by omega))
        (K/2) (by linarith only [small]) h1
      rw [show 2*(K/2) = K by ring] at ht
      linarith only [hε,ha',hn',ht]
  exact aux M le_rfl

end
end RingGap
