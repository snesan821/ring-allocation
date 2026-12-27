import Radius

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem tilt_square (hn : 3 ≤ n) (i : Mark n) (x : State n) :
    jobs n (fun a => tilt i (update x a)^2) ≤ tilt i x ^ 2 + 4/n := by
  have aux (j : Mark n) (hj : 0 ≤ tilt j x) :
      jobs n (fun a => tilt j (update x a)^2) ≤ tilt j x ^ 2 + 4/n := by
    rcases hj.eq_or_lt with hz|hp
    · simpa only [← hz,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_add] using tilt_noise hn j x
    have he := (jobs n).eq (f := fun a => tilt j (update x a)^2)
      (g := fun a => (tilt j (update x a) - tilt j x)^2 +
        (2*tilt j x)*(tilt j (update x a) - tilt j x) + tilt j x^2) (fun a => by ring)
    rw [he,Avg.add,Avg.const,Avg.add,Avg.scale]
    linarith only [tilt_noise hn j x,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*tilt j x by positivity) (tilt_drift hn j x hp)]
  rcases le_total 0 (tilt i x) with hp|hn'
  · exact aux i hp
  have he (y) : tilt (turnBit i) y = -tilt i y := by
    rw [← grade_real,bit_grade,Int.cast_neg,grade_real]
  simpa only [he,neg_sq] using aux (turnBit i) (by rw [he]; linarith)

theorem depth_edge (p : PairState n) (i : Mark n) :
    (depth p i : ℝ)^2 ≤ (tilt i p.1)^2 ∧ (depth p i : ℝ)^2 ≤ (tilt i p.2)^2 := by
  have hh : 0 ≤ (depth p i : ℝ) := by exact_mod_cast depth_zero_le p i
  rw [← grade_real,← grade_real,← sq_abs ((grade i p.1 : ℝ)),← sq_abs ((grade i p.2 : ℝ))]
  constructor
  · exact pow_le_pow_left₀ hh (by exact_mod_cast min_le_left |grade i p.1| |grade i p.2|) _
  · exact pow_le_pow_left₀ hh (by exact_mod_cast min_le_right |grade i p.1| |grade i p.2|) _

theorem depth_mean (hn : 3 ≤ n) (p : PairState n) (i : Mark n) :
    jobs n (fun a => (depth (same p a) i : ℝ)^2) ≤ (depth p i : ℝ)^2 + 4/n := by
  rcases le_total |grade i p.1| |grade i p.2| with h|h
  · rw [depth,min_eq_left h,Int.cast_abs,sq_abs,grade_real]
    exact le_trans ((jobs n).mono fun a => (depth_edge (same p a) i).1) (tilt_square hn i p.1)
  · rw [depth,min_eq_right h,Int.cast_abs,sq_abs,grade_real]
    exact le_trans ((jobs n).mono fun a => (depth_edge (same p a) i).2) (tilt_square hn i p.2)

theorem sizeR_mono {p : PairState n} {i j u v : Mark n}
    (hi : depth p i ≤ depth p u) (hj : depth p j ≤ depth p v) :
    sizeR p i j ≤ sizeR p u v := by
  have ha : 0 ≤ (depth p i : ℝ) := by exact_mod_cast depth_zero_le p i
  have hb : 0 ≤ (depth p j : ℝ) := by exact_mod_cast depth_zero_le p j
  unfold sizeR
  gcongr

theorem radial_mean (hn : 3 ≤ n) {p : PairState n} (hw : wide p) (hq : ¬opp p) :
    (∀ a, wide (same p a)) ∧ jobs n (fun a => radial (same p a)) ≤ radial p + 8/n := by
  obtain ⟨h,k,i,j,hs,hi,hj,_,he⟩ := minimizes hw hq
  have hh (a : Mark n) : wide (same p a) ∧ radial (same p a) ≤ sizeR (same p a) i j := by
    obtain ⟨u,hu,hu'⟩ := cut_next hn hq hi a
    obtain ⟨v,hv,hv'⟩ := cut_next hn hq hj a
    exact ⟨⟨_,wide_pair hs hu hv⟩,(radius_le hs hu hv).trans (sizeR_mono hu' hv')⟩
  refine ⟨fun a => (hh a).1,le_trans ((jobs n).mono fun a => (hh a).2) ?_⟩
  rw [he]
  simp only [sizeR,Avg.add,Avg.const]
  rw [show (8:ℝ)/n = 4/n + 4/n by ring]
  linarith only [depth_mean hn p i,depth_mean hn p j]

end
end RingGap
