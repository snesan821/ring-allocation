import ResidualDrop

namespace RingGap.Fit
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n] {i : Fin n} {r R : ℕ} {x : State n} {a K δ : ℝ} {w : Field n}

theorem zero_cut (hw : Certificate (segment i r) a x w)
    (ha : 0 < a) (hd : 0 ≤ δ) (hs : ∀ k < r, -δ ≤ slope (site i k) x)
    (hk : r*(δ+a) ≤ K/100) {c : ℕ} (hc : c < r) (hz : w (site i c) = 0) :
    ∀ j ≤ r, prefixW w i j ≤ r*(K/100) := by
  have hp : 0 ≤ K/100 := le_trans (by positivity) hk
  have h0 : prefixW w i (c+1) = 0 := by rw [prefix_succ,hz]
  intro j hj
  rcases le_total j (c+1) with h|h
  · have hl : 0 ≤ residual w (site i (c+1)) := by
      rw [residual,site_succ,add_sub_cancel_right,hz,sub_zero]
      exact hw.pos _
    have each (k) (h' : k ∈ range (c+1-j)) :
        -(K/100) ≤ residual w (site i (j+k)) := by
      have := mem_range.mp h'
      linarith only [hl,residual_order hw ha hd hs hk (show j+k ≤ c+1 by omega) (by omega)]
    have ht := sum_le_sum each
    rw [sum_const,card_range,nsmul_eq_mul,← difference,Nat.add_sub_of_le h,h0] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show c+1-j ≤ r by omega)) hp]
  · have hl : residual w (site i c) ≤ 0 := by
      rw [residual,hz]
      exact sub_nonpos.mpr (hw.pos _)
    have each (k) (h' : k ∈ range (j-(c+1))) :
        residual w (site i (c+1+k)) ≤ K/100 := by
      have := mem_range.mp h'
      linarith only [hl,residual_order hw ha hd hs hk
        (show c ≤ c+1+k by omega) (by omega)]
    have ht := sum_le_sum each
    rw [sum_const,card_range,nsmul_eq_mul,← difference,Nat.add_sub_of_le h,h0,sub_zero] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp)

/-- The same fit certifies a large radius and positive dual weight on
every edge when each side of the drop has enough room. -/
theorem all_active (hn : 3 ≤ n) (hw : Certificate (segment i r) a x w)
    (ha : 0 < a) (hd : 0 ≤ δ) (hs : ∀ k < r, -δ ≤ slope (site i k) x)
    (hk : r*(δ+a) ≤ K/100) (hp : 0 < K) (hR : 0 < R) (hr : r ≤ 16*R) (hn' : r < n)
    {u m : ℕ} (hu : R ≤ u) (hv : u+m+R ≤ r) (h : K ≤ down (site i u) m x) :
    √R*K/16 ≤ radius hn (segment i r) ha x ∧ ∀ c < r, 0 < w (site i c) := by
  obtain ⟨j,hj,hm⟩ : ∃ j ≤ r, R*K/4 ≤ prefixW w i j := by
    rcases high_ends hw ha hd hs hk hu hv h with h1|h1
    · exact ⟨R,by omega,h1⟩
    · exact ⟨r-R,by omega,h1⟩
  have hr' : (r:ℝ) ≤ 16*R := by exact_mod_cast hr
  have hv' : 0 < (R:ℝ) := by exact_mod_cast hR
  constructor
  · have hs' : √r ≤ 4*√R := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hv'.le]
      linarith only [hr']
    have ht := (hm.trans (dual_bound hn ha hn' hw _)).trans
      (mul_le_mul_of_nonneg_right hs' (sqrt_nonneg _))
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hv')
    rw [← mul_div_assoc,← mul_assoc,← sq,sq_sqrt hv'.le]
    linarith only [ht]
  · intro c hc
    by_contra! hv
    have ht := zero_cut hw ha hd hs hk hc (le_antisymm hv (hw.pos _)) j hj
    linarith only [ht,hm,mul_le_mul_of_nonneg_right hr' hp.le,mul_pos hv' hp]

end
end RingGap.Fit
