import SegmentMass

namespace RingGap.Fit
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n] {i : Fin n} {r : ℕ} {x : State n} {a K δ : ℝ} {w : Field n}

/-- Summing the primal constraints along a subinterval. -/
theorem residual_drop (hw : Certificate (segment i r) a x w)
    (hd0 : 0 ≤ δ) (hs : ∀ k < r, -δ ≤ slope (site i k) x) (j m : ℕ) (hm : j+m ≤ r) :
    down (site i j) m x - m*(δ+a) ≤
      residual w (site i j) - residual w (site i (j+m)) := by
  induction m with
  | zero => simp [down]
  | succ m ih =>
    have h : j+m < r := by omega
    have hb := hw.bound (site i (j+m)) (mem_image.mpr ⟨_,mem_range.mpr h,rfl⟩)
    unfold fitted at hb
    have hd := hs (j+m) h
    have h' := ih (by omega)
    unfold down at h' ⊢
    rw [sum_range_succ,← site_add,← Nat.add_assoc,site_succ,Nat.cast_succ]
    unfold slope at hd h' ⊢
    cases max_choice (load (site i (j+m)) x - load (site i (j+m)+1) x) 0 <;>
      linarith

/-- The residual cannot rise by more than K/100 anywhere in the interval. -/
theorem residual_order (hw : Certificate (segment i r) a x w)
    (ha : 0 < a) (hd : 0 ≤ δ) (hs : ∀ k < r, -δ ≤ slope (site i k) x)
    (hk : r*(δ+a) ≤ K/100) {u v : ℕ} (hu : u ≤ v) (hv : v ≤ r) :
    residual w (site i v) ≤ residual w (site i u) + K/100 := by
  have h := residual_drop hw hd hs u (v-u) (by omega)
  rw [Nat.add_sub_of_le hu] at h
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show v-u ≤ r by omega))
    (show 0 ≤ δ+a by positivity)
  linarith only [hh,h,hk,down_pos (site i u) (v-u) x]

theorem high_ends (hw : Certificate (segment i r) a x w)
    (ha : 0 < a) (hd : 0 ≤ δ) (hs : ∀ k < r, -δ ≤ slope (site i k) x)
    (hk : r*(δ+a) ≤ K/100) {R u m : ℕ} (hu : R ≤ u) (hv : u+m+R ≤ r)
    (h : K ≤ down (site i u) m x) :
    R*K/4 ≤ prefixW w i R ∨ R*K/4 ≤ prefixW w i (r-R) := by
  have ht := residual_drop hw hd hs u m (by omega)
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show m ≤ r by omega))
    (show 0 ≤ δ+a by positivity)
  have hz {j k : ℕ} (a1 : j ≤ k) (a2 : k ≤ r) := residual_order hw ha hd hs hk a1 a2
  rcases le_total (K/3) (residual w (site i u)) with he|he
  · left
    have each (j) (hj : j ∈ range R) : K/4 ≤ residual w (site i j) := by
      have := mem_range.mp hj
      linarith only [he,hz (show j ≤ u by omega) (by omega),hk,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show 0 ≤ δ+a by positivity)]
    have hl := sum_le_sum each
    rw [sum_const,card_range,nsmul_eq_mul] at hl
    have hw' := difference w i 0 R
    simp only [zero_add] at hw'
    have hp : 0 ≤ prefixW w i 0 := hw.pos _
    linarith only [hl,hw',hp]
  · right
    have each (j) (hj : j ∈ range R) : residual w (site i (r-R+j)) ≤ -K/4 := by
      have := mem_range.mp hj
      linarith only [he,hz (show u+m ≤ r-R+j by omega) (by omega),hk,h,ht,hb,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show 0 ≤ δ+a by positivity)]
    have hl := sum_le_sum each
    rw [sum_const,card_range,nsmul_eq_mul,← difference] at hl
    have hp : 0 ≤ prefixW w i (r-R+R) := hw.pos _
    linarith only [hl,hp]

end
end RingGap.Fit
