import SeriesCover

namespace RingGap.Fit
noncomputable section
open Real
set_option exponentiation.threshold 900
variable {n : ℕ} [NeZero n] {μ : Weights (State n)} {d : ℝ}

theorem next_cost (j : ℕ) (d : ℝ) :
    cutoff (j+1)^((2:ℝ)+d) =
      (ratio^2*(cutoff 0*ratio)^d)*(ratio^d)^j*cutoff j^2 := by
  have hp := zero_lt_one.trans ratio_gt
  have h0 := cutoff_pos 0
  have he : cutoff (j+1) = cutoff j*ratio := by
    rw [cutoff_pow,cutoff_pow j,pow_succ,mul_assoc]
  have he' : cutoff (j+1) = (cutoff 0*ratio)*ratio^j := by
    rw [he,cutoff_pow j]; ring
  rw [rpow_add (cutoff_pos _),rpow_two]
  nth_rw 1 [he]
  rw [he',mul_rpow (mul_pos h0 hp).le (pow_pos hp _).le,
    ← rpow_natCast_mul hp.le,mul_comm (j:ℝ),rpow_mul_natCast hp.le]
  ring

theorem cover_edge (x : State n) (i : Fin n) (hd : 0 < d) :
    ∃ j, |slope i x|^((2:ℝ)+d) ≤ cutoff 0^((2:ℝ)+d) +
      cutoff (j+1)^((2:ℝ)+d)*large (cutoff j) i x := by
  have hp (j) := mul_nonneg (rpow_nonneg (cutoff_pos (j+1)).le (2+d))
    ((large_test (cutoff j) i).pos x)
  have he : ∃ j, |slope i x| ≤ cutoff j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (|slope i x|/cutoff 0) ratio_gt
    exact ⟨j,by rw [cutoff_pow]; exact ((div_lt_iff₀' (cutoff_pos 0)).mp hj).le⟩
  have hs := Nat.find_spec he
  cases hv : Nat.find he with
  | zero =>
    rw [hv] at hs
    exact ⟨0,(rpow_le_rpow (abs_nonneg _) hs (by positivity : (0:ℝ) ≤ 2+d)).trans
      (le_add_of_nonneg_right (hp 0))⟩
  | succ j =>
    rw [hv] at hs
    have hh : cutoff j < |slope i x| := lt_of_not_ge (Nat.find_min he (by omega))
    refine ⟨j,?_⟩
    rw [large,ite_eq_left hh,mul_one]
    exact le_add_of_nonneg_of_le (rpow_nonneg (cutoff_pos _).le _)
      (rpow_le_rpow (abs_nonneg _) hs (by positivity))

/-- A uniform moment strictly above two in the given normalized process. -/
theorem slopeGain : SlopeGain := by
  obtain ⟨d,hd,hg⟩ := choose_gain
  let r := ratio^d * decay
  let c := ratio^2*(cutoff 0*ratio)^d
  have hp := zero_lt_one.trans ratio_gt
  have h0 := cutoff_pos 0
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := mul_pos (rpow_pos_of_pos hp _) decay_pos
  let a (j : ℕ) := c*10^712 * (((j:ℝ)+1)^2*r^j)
  have ha : Summable a := (geo_price hr.le hg).mul_left _
  refine ⟨2+d,cutoff 0^((2:ℝ)+d) + ∑' j, a j,by linarith,
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos h0 _) (tsum_nonneg fun j => by unfold a; positivity),?_⟩
  intro n inst hn μ s i
  have h (j) := large_test (cutoff j) i
  let p : ℝ := 2+d
  refine weighted_cover μ (fun x => |slope i x|^p) _
    (fun j x => cutoff (j+1)^p * large (cutoff j) i x) a
    (fun _ => by positivity) (by positivity)
    (fun j x => mul_nonneg (rpow_nonneg (cutoff_pos _).le _) ((h j).pos _))
    (fun x => cover_edge x i hd) ?_ ?_ ha
  · intro j
    simp_rw [mul_left_comm (μ.w _) (cutoff _ ^ p)]
    exact (μ.sums (h j).pos (h j).bound).mul_left _
  intro j
  unfold Weights.mean
  simp_rw [mul_left_comm (μ.w _) (cutoff _ ^ p),tsum_mul_left]
  change cutoff (j+1)^((2:ℝ)+d) * μ.mean (large (cutoff j) i) ≤ _
  rw [next_cost, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (edge_decay hn s i j)
    (show 0 ≤ c * (ratio^d)^j by positivity)).trans ?_
  unfold a r
  rw [mul_pow (ratio^d)]
  exact le_of_eq (by ring)

end
end RingGap.Fit
