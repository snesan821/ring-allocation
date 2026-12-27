import FitInner

namespace RingGap.Fit
noncomputable section
open Finset Real
open scoped Fin.NatCast
variable {n : ℕ} [NeZero n] {i : Fin n} {r : ℕ}

def site (i : Fin n) (k : ℕ) := i + (k:Fin n)
def segment (i : Fin n) (r : ℕ) := (range r).image (site i)

@[simp] theorem site_zero (i : Fin n) : site i 0 = i := by simp [site]
@[simp] theorem site_add (i : Fin n) (j k : ℕ) : site i (j+k) = site (site i j) k := by
  simp [site,add_assoc]
theorem site_succ (i : Fin n) (j : ℕ) : site i (j+1) = site i j + 1 := by
  simp [site,add_assoc]

theorem inject (i : Fin n) (hr : r ≤ n) : Set.InjOn (site i) ↑(range r) := by
  intro j hj k hk h
  have hu := congrArg Fin.val (add_left_cancel (show i+(j:Fin n) = i+(k:Fin n) from h))
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hr),
    Nat.mod_eq_of_lt ((mem_range.mp hk).trans_le hr)] using hu

theorem outside_first (i : Fin n) (hr : r < n) : i-1 ∉ segment i r := by
  intro h
  obtain ⟨k,hk,he⟩ := mem_image.mp h
  have h1 := mem_range.mp hk
  have hs : site i (k+1) = site i 0 := by rw [site_succ,he,sub_add_cancel,site_zero]
  have := inject i (le_refl n) (mem_range.mpr (by omega : k+1 < n))
    (mem_range.mpr (by omega : 0 < n)) hs
  omega

theorem segment_size (i : Fin n) (r : ℕ) :
    ((touches (segment i r)).card:ℝ) ≤ 2*r := by
  have h : (segment i r).card ≤ r := card_image_le.trans_eq (card_range _)
  have hu := card_union_le (segment i r) ((segment i r).image (fun i => i+1))
  exact_mod_cast (show (touches (segment i r)).card ≤ 2*r from
    hu.trans ((Nat.add_le_add h (card_image_le.trans h)).trans (by omega)))

def prefixW (w : Field n) (i : Fin n) (k : ℕ) := w (site i k - 1)

theorem prefix_succ (w : Field n) (i : Fin n) (k : ℕ) :
    prefixW w i (k+1) = w (site i k) := by simp only [prefixW,site_succ,add_sub_cancel_right]

theorem difference (w : Field n) (i : Fin n) (j k : ℕ) :
    prefixW w i (j+k) - prefixW w i j =
      ∑ t ∈ range k, residual w (site i (j+t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← ih,← Nat.add_assoc,prefix_succ]
    unfold residual prefixW
    ring

variable {a : ℝ} {w : Field n} {x : State n}

theorem dual_bound (hn : 3 ≤ n) (ha : 0 < a) (hr : r < n)
    (hw : Certificate (segment i r) a x w) (j : Fin n) :
    w j ≤ √r * radius hn (segment i r) ha x := by
  have hp : 0 ≤ radius hn (segment i r) ha x := sqrt_nonneg _
  by_cases hj : j ∈ segment i r
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hkr : k+1 ≤ r := mem_range.mp hk
    have ht := difference w i 0 (k+1)
    simp only [zero_add,prefix_succ,show prefixW w i 0 = 0 by
      simpa [prefixW] using hw.off _ (outside_first i hr),sub_zero] at ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [ht,mul_pow,sq_sqrt (Nat.cast_nonneg _),radius_sq hn ha hw]
    have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (k+1))
      (r := fun j => residual w (site i j)) (f := fun _ => (1:ℝ))
      (g := fun j => residual w (site i j) ^ 2) (by simp)
      (fun _ _ => sq_nonneg _) (by simp)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hs
    refine hs.trans (mul_le_mul (Nat.cast_le.mpr hkr) ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))
    rw [← sum_image (f := fun j => residual w j ^ 2) (inject i (hkr.trans hr.le))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hw.off j hj]
  positivity

end
end RingGap.Fit
