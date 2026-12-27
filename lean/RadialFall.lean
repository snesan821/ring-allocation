import SmallDepth

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem half_drop (hn : 3 ≤ n) {p : PairState n} (hq : ¬opp p) {h k : ℤ} {i j : Mark n}
    (hs : separated h k) (hi : cuts p h i) (hj : cuts p k j)
    (hd : downhill p i) (hd' : depth p j = 0 ∨ downhill p j)
    (hp : 0 < depth p i) :
    ∃ a, downhill p a ∧ radial (same p a) ≤ sizeR p i j - (depth p i : ℝ)/2 := by
  have hh : 0 < (depth p i : ℝ) := by exact_mod_cast hp
  have hu := depth_falls hn hd
  have ht := radius_le hs (cut_fixed hd hi) (cut_fixed hd hj)
  by_cases hl : 2 * depth p j < depth p i
  · refine ⟨i,hd,?_⟩
    by_cases ha : 2 ≤ depth p i
    · exact ht.trans (large_step ha hl hu (depth_other hd j) (depth_zero_le _ _))
    have := depth_zero_le p j
    have he : depth p i = 1 := by omega
    have he' : depth p j = 0 := by omega
    rw [tiny hn hq hs hi hj hd he he',sizeR,he,he']
    norm_num
  have hb : 1 ≤ depth p j := by omega
  have he := hd'.resolve_left (by omega)
  by_cases hs' : headV j = footV i
  · refine ⟨j,he,?_⟩
    have h1 := depth_safe he (no_loop hd he hs') (.inr hd)
    have h2 : radial (same p j) ≤ sizeR p j i - (depth p j : ℝ) :=
      (radius_le (Or.symm hs) (cut_fixed he hj) (cut_fixed he hi)).trans
      (safe_step hb (depth_falls hn he) h1 (depth_zero_le _ _))
    unfold sizeR at h2 ⊢
    have hx : (depth p i : ℝ) ≤ 2*depth p j := by exact_mod_cast le_of_not_gt hl
    linarith only [hx,h2]
  · refine ⟨i,hd,?_⟩
    have h2 : sizeR (same p i) i j ≤ sizeR p i j - (depth p i : ℝ) :=
      safe_step (by omega) hu (depth_safe hd hs' (.inr he)) (depth_zero_le _ _)
    exact ht.trans (h2.trans (by linarith only [hh]))

theorem fall_exists (hn : 3 ≤ n) {p : PairState n} (hw : wide p) (hq : ¬opp p) :
    ∃ a, downhill p a ∧ radial p ≤ 12 * (max (radial p - radial (same p a)) 0)^2 := by
  obtain ⟨h,k,i,j,hs,hi,hj,hle,hr⟩ := minimizes hw hq
  have hp := two_pos hq hs hi hj hle
  obtain ⟨u,hu,hu',du⟩ := orient hq hi
  obtain ⟨v,hv,hv',dv⟩ := orient hq hj
  obtain ⟨a,hd,ha⟩ := half_drop hn hq hs hu hv (du.resolve_left (by omega)) dv (by omega)
  refine ⟨a,hd,?_⟩
  have hx : sizeR p u v = radial p := by rw [hr,sizeR,sizeR,hu',hv']
  rw [hx,hu'] at ha
  have h1 : 1 ≤ (depth p i : ℝ) := by exact_mod_cast show 1 ≤ depth p i by omega
  have h2 : (depth p j : ℝ)^2 ≤ (depth p i : ℝ)^2 :=
    pow_le_pow_left₀ (by exact_mod_cast depth_zero_le _ _) (by exact_mod_cast hle) _
  have h3 : (depth p i : ℝ)/2 ≤ max (radial p - radial (same p a)) 0 :=
    le_max_of_le_left (by linarith only [ha])
  have h4 : radial p ≤ 3 * (depth p i : ℝ)^2 := by
    rw [hr,sizeR]
    nlinarith only [h1,h2,sq_nonneg ((depth p i : ℝ) - 1)]
  linarith only [h4,pow_le_pow_left₀ (by linarith only [h1]) h3 2]

theorem radial_second (hn : 3 ≤ n) {p : PairState n} (hw : wide p) (hq : ¬opp p) :
    radial p / (12*n) ≤ jobs n (fun a => (max (radial p - radial (same p a)) 0)^2) := by
  obtain ⟨a,hd,ha⟩ := fall_exists hn hw hq
  have he : same p (turnBit a) = same p a := by
    simp only [same,joint,update,(down_pick hd).1,(down_pick hd).2]
    have hu (x : State n) (hx : 0 < grade a x) : pick x (turnBit a) = footV a := by
      rw [grade_pick,bit_grade,ite_eq_left (by omega),(bit_ends a).1]
    rw [hu p.1 hd.1,hu p.2 hd.2]
  have hne : a ≠ turnBit a := by
    obtain ⟨v,_|_⟩ := a <;> simp [turnBit]
  let f (b : Mark n) := (max (radial p - radial (same p b)) 0)^2
  have hs : ∑ b ∈ ({a,turnBit a} : Finset (Mark n)), f b ≤ ∑ b, f b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simp only [sum_insert (by simpa using hne : a ∉ ({turnBit a} : Finset (Mark n))),
    sum_singleton,f,he] at hs
  have h := NeZero.pos n
  rw [jobs_sum,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

end
end RingGap
