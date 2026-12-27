import ChainGap

namespace RingGap
noncomputable section
open Sharp

/-- The sharp estimate on normalized invariant profiles. The shift in
the finite averages may depend on their length. The requested count k
is deterministic and independent of this choice. -/
theorem sharpStationary : StationarySquare := by
  obtain ⟨p,c,hp,hc,hs⟩ := Fit.slopeGain
  let d := min 1 (p-2)
  have hd : 0 < d := lt_min zero_lt_one (by linarith)
  have hd' : d ≤ 1 := min_le_left _ _
  have he : 2+d ≤ p := by linarith only [min_le_right (1:ℝ) (p-2),show d = min 1 (p-2) from rfl]
  have hc' : 1 ≤ c+3 := by linarith
  obtain ⟨A,hA,ha⟩ := maximum_slope hd hd' hc'
  obtain ⟨B,hB,hb⟩ := Sharp.budget hd hc'
  obtain ⟨P,hP,hu⟩ := poly_exp 6 (by norm_num : (1:ℝ) < 2)
  let C := 24*P+3672*B+4*A
  have hC : 0 ≤ C := by unfold C; linarith only [hP,hA,hB]
  refine ⟨8*(2*10^130+32*C),by positivity,?_⟩
  intro n inst hn μ _ s
  obtain ⟨L,hL⟩ := regular_starts s hd hd' he (hs n hn μ s) (2*n^3100)
  let J := Nat.clog 2 n
  have hJ : n ≤ 2^J := Nat.le_pow_clog (by decide) _
  have hJ' : 2^J ≤ 2*n := by
    have h0 : 0 < J := Nat.clog_pos (by decide) (by omega)
    have hu : 2^(J-1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    calc
      2^J = 2 * 2^(J-1) := by rw [← pow_succ',Nat.sub_add_cancel h0]
      _ ≤ _ := Nat.mul_le_mul_left _ hu.le
  refine stationary_bound s gap2 (fun _ => sq_nonneg _)
    (fun x c => by rw [gap2,gap2,gap_shift]) ?_
  intro k
  let H := n^3100+L+(k+k)+1
  have : NeZero H := ⟨by unfold H; omega⟩
  have hv : n^3100 ≤ H := by unfold H; omega
  have hw := hb n hn _ H hv (hL (2*H) (by unfold H; omega))
  obtain ⟨m,hm,hm'⟩ := square_memory (H := H) hn hv
  have ht := ha n J _ _ hJ' (hL H (by unfold H; omega)) m (by omega)
  have hq := all_levels hn hw hm.le hJ' hA hB hP hu ht
  have hg := chain_gap hJ hC hq hm'
  linarith only [hg,start_square (n := n) (H := H) (k := k) (by unfold H; omega) m]

end
end RingGap
