import FitInner
import ValleyDrift
import Holds

namespace RingGap
noncomputable section
open Finset RingGap.Small
variable {n H : ℕ} [NeZero n] [NeZero H]

theorem later_extend {f : State n → ℝ} (hf : ∀ x, 0 ≤ f x) {j m : ℕ}
    (hj : j ≤ m) (hm : m ≤ H) :
    later (start H n) j f ≤ 2*start (H+m) n f := by
  refine later_le _ fun u hu => ?_
  let g := fun i => chain i (0 : State n) f
  have hg (i) : 0 ≤ g i := Avg.ge _ hf
  have ht : ∑ i ∈ range H, g (i+u) ≤ ∑ i ∈ range (H+m), g i := by
    have hs := sum_le_sum_of_subset_of_nonneg
      (range_mono (show u+H ≤ H+m by omega)) (fun i _ _ => hg i)
    rw [sum_range_add] at hs
    simp_rw [Nat.add_comm _ u]
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => hg i)) hs
  have hp : 0 < (H:ℝ) := by exact_mod_cast NeZero.pos H
  rw [after_eq,start_eq,start_eq]
  simp_rw [← compose]
  rw [← mul_div_assoc,div_le_div_iff₀ hp (by rw [Nat.cast_add]; positivity)]
  change (∑ i ∈ range H, g (i+u)) * ((H+m:ℕ):ℝ) ≤ _ * _
  have h1 : ((H+m:ℕ):ℝ) ≤ 2*H := by exact_mod_cast (show H+m ≤ 2*H by omega)
  refine (mul_le_mul ht h1 (Nat.cast_nonneg _) (sum_nonneg fun i _ => hg i)).trans_eq ?_
  unfold g
  ring

/-- Only the loss on a specified initial event is needed. Use the
positive part of the generator and telescope from the flat profile. -/
theorem retain {U A D : State n → ℝ}
    (ha : ∀ x, 0 ≤ A x ∧ A x ≤ 1)
    (hp : ∀ x, 0 ≤ U x) (hz : U 0 = 0)
    (hd : ∀ x, 0 ≤ D x) (h : ∀ x, gen U x ≤ D x)
    {m : ℕ} (hm : m ≤ H) (j : ℕ) (hj : j ≤ m) :
    n * start H n (fun x => A x * (U x - slow j x U)) ≤
      j * start (H+m) n D := by
  let C := fun x => D x - gen U x
  have hc (x) : 0 ≤ C x := sub_nonneg.mpr (h x)
  have cost : start (H+m) n C ≤ start (H+m) n D := by
    unfold C
    rw [Avg.sub]
    exact sub_le_self _ (Valley.positive_drift U hp hz)
  induction j with
  | zero =>
    have hh (x : State n) : slow 0 x U = U x := rfl
    simp only [hh,sub_self,mul_zero,Avg.const,Nat.cast_zero,zero_mul,le_refl]
  | succ j ih =>
    have aux (x y : State n) : n * (A x * (U y - slow 1 y U)) ≤ (1/2)*C y := by
      change n * (A x * (U y - (U y + chain 1 y U)/2)) ≤ _
      rw [chain_eq,Function.iterate_one]
      have h1 : -A x * gen U y ≤ C y := by
        unfold C
        linarith only [mul_nonneg (sub_nonneg.mpr (ha x).2) (hc y),
          mul_nonneg (ha x).1 (hd y)]
      unfold gen at h1
      linarith only [h1]
    have one (x : State n) :
        n * (A x * (U x - slow (j+1) x U)) ≤
        n * (A x * (U x - slow j x U)) + (1/2)*slow j x C := by
      have ht := (slow j x).mono (aux x)
      rw [Avg.scale,Avg.scale,Avg.sub,Avg.scale,← slow_last] at ht
      linarith only [ht]
    have ht := (start H n).mono one
    rw [Avg.scale,Avg.add,Avg.scale,Avg.scale] at ht
    rw [Nat.cast_succ]
    have hh := (later_extend hc (Nat.le_of_succ_le hj) hm).trans
      (mul_le_mul_of_nonneg_left cost (by norm_num))
    change start H n (fun x => slow j x C) ≤ _ at hh
    linarith only [ht,ih (by omega),hh]

end
end RingGap
