import Downhill

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem tiny (hn : 3 ≤ n) {p : PairState n} (hq : ¬opp p)
    {h k : ℤ} {i j : Mark n} (hs : separated h k) (hi : cuts p h i) (hj : cuts p k j)
    (hd : downhill p i) (ha : depth p i = 1) (hb : depth p j = 0) :
    radial (same p i) = 1 := by
  by_cases ho : opp (same p i)
  · exact radius_opp ho
  have ha' := cut_fixed hd hi
  have hb' := cut_fixed hd hj
  have hz : depth (same p i) i = 0 := by rw [depth_falls hn hd,ha]; rfl
  have hx := (quiet_zero ho ha' hz).2
  rw [diff_same p i ((down_pick hd).1.trans (down_pick hd).2.symm)] at hx
  have hy := (quiet_zero hq hj hb).2
  have he : headV j ≠ footV i ∧ footV j ≠ footV i := by
    unfold separated at hs
    constructor <;> intro e <;> rw [e] at hy <;> omega
  have hl := depth_safe hd he.1 (.inl he.2)
  have ht := depth_zero_le (same p i) j
  have hz' : depth (same p i) j = 0 := by omega
  refine le_antisymm ((radius_le hs ha' hb').trans ?_) (radius_one _)
  simp [sizeR,hz,hz']

theorem large_step {a b u v : ℤ} (ha : 2 ≤ a)
    (hlt : 2*b < a) (hu : u = a-1) (hv : v ≤ b+1) (hv' : 0 ≤ v) :
    1 + (u:ℝ)^2 + (v:ℝ)^2 ≤ (1 + (a:ℝ)^2 + (b:ℝ)^2) - a/2 := by
  have h : 4*b + 4 ≤ 3*a := by omega
  have ht : (v:ℝ)^2 ≤ ((b:ℝ)+1)^2 :=
    pow_le_pow_left₀ (by exact_mod_cast hv') (by exact_mod_cast hv) _
  rw [hu,Int.cast_sub,Int.cast_one]
  linarith only [show 4*(b:ℝ)+4 ≤ 3*a by exact_mod_cast h,ht]

theorem safe_step {a b u v : ℤ} (ha : 1 ≤ a)
    (hu : u = a-1) (hv : v ≤ b) (hv' : 0 ≤ v) :
    1 + (u:ℝ)^2 + (v:ℝ)^2 ≤ (1 + (a:ℝ)^2 + (b:ℝ)^2) - a := by
  have ht : (v:ℝ)^2 ≤ (b:ℝ)^2 :=
    pow_le_pow_left₀ (by exact_mod_cast hv') (by exact_mod_cast hv) _
  rw [hu,Int.cast_sub,Int.cast_one]
  linarith only [show 1 ≤ (a:ℝ) by exact_mod_cast ha,ht]

end
end RingGap
