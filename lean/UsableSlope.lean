import SlopeMoment

namespace RingGap.Sharp
noncomputable section
open Finset Real Filter Topology
variable {n M : ℕ} [NeZero n] {μ : Weights (State n)} {d C p : ℝ}

def moment (d : ℝ) (i : Fin n) (x : State n) := |slope i x|^((2:ℝ)+d)

def Regular (E : Avg (State n)) (M : ℕ) (d C : ℝ) : Prop :=
  ∀ j ≤ M, ∀ i, after E j (moment d i) ≤ C

theorem split_moment {L : ℝ} (hl : 1 ≤ L) (hd0 : 0 < d) (hd : d ≤ 1) (i : Fin n) (x : State n) :
    moment d i x ≤ min (moment d i x) (L^3) + (1/L)*gap2 x^2 := by
  have hp : 0 < L := by linarith
  by_cases h : |slope i x| ≤ L
  · have ht := (rpow_le_rpow (abs_nonneg _) h (by positivity : (0:ℝ) ≤ 2+d)).trans
      (rpow_le_rpow_of_exponent_le hl (show 2+d ≤ (3:ℕ) by push_cast; linarith))
    rw [rpow_natCast] at ht
    rw [min_eq_left (show moment d i x ≤ L^3 from ht)]
    exact le_add_of_nonneg_right (by positivity)
  have hu : |slope i x| ≤ gap x :=
    abs_sub_le_iff.mpr ⟨pair_le_gap x i (i+1),pair_le_gap x (i+1) i⟩
  have hh := le_of_not_ge h
  have ht := rpow_le_rpow_of_exponent_le (hl.trans hh) (show 2+d ≤ (3:ℕ) by push_cast; linarith)
  rw [rpow_natCast] at ht
  have hw := (mul_le_mul hh (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by positivity)
    (abs_nonneg _))
  refine le_add_of_nonneg_of_le (le_min (rpow_nonneg (abs_nonneg _) _) (by positivity)) ?_
  rw [one_div,le_inv_mul_iff₀ hp]
  unfold gap2 moment
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,hw,
    mul_le_mul_of_nonneg_right hu (pow_nonneg (gap_nonneg x) 3)]

theorem usable (s : Invariant μ) (hd : 0 < d) (hd' : d ≤ 1) (he : 2+d ≤ p)
    (i : Fin n) (hs : ∃ a ≤ C, HasSum (fun x => μ.w x * |slope i x| ^ p) a)
    (j : ℕ) :
    ∀ᶠ k in atTop, after (start (k+1) n) j (moment d i) ≤ C+3 := by
  let L := 10^10*(n:ℝ)^6
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast NeZero.pos n))
  let f (x : State n) := min (moment d i x) (L^3)
  have ht : Test (L^3) f := by
    refine ⟨fun _ => le_min (rpow_nonneg (abs_nonneg _) _) (by unfold L; positivity),
      fun _ => min_le_right _ _,fun x c => ?_⟩
    change f (shift x c) = _
    simp [f,moment,slope,load,shift]
  obtain ⟨a,ha,hs⟩ := hs
  have hu : μ.mean f ≤ C+1 := by
    have hh := hs.add μ.total
    refine le_trans ((μ.sums ht.pos ht.bound).tsum_le_tsum (fun x => ?_) hh.summable)
      (by rw [hh.tsum_eq]; linarith only [ha])
    change _ ≤ μ.w x * |slope i x|^p + μ.w x
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ (μ.pos x)
    refine le_trans (min_le_left _ _) ?_
    rcases le_total |slope i x| 1 with h|h
    · exact (rpow_le_one (abs_nonneg _) h (by positivity : (0:ℝ) ≤ 2+d)).trans
        (le_add_of_nonneg_left (by positivity))
    exact (rpow_le_rpow_of_exponent_le h he).trans (le_add_of_nonneg_right zero_le_one)
  have hb := empirical_tendsto s (ht.iter j)
  rw [s.iter ht] at hb
  filter_upwards [hb.eventually (gt_mem_nhds (show μ.mean f < C+2 by linarith)),
    eventually_ge_atTop j] with k hk hj
  have hh : after (start (k+1) n) j f ≤ C+2 := by
    simp only [after_eq,chain_eq]
    exact le_of_lt hk
  have hv := (after (start (k+1) n) j).mono (split_moment hl hd hd' i)
  rw [Avg.add,Avg.scale] at hv
  have h4 := mul_le_mul_of_nonneg_left (shifted_fourth (n := n) (H := k+1)
    (Nat.le_succ_of_le hj)) (show 0 ≤ 1/L from one_div_nonneg.mpr (zero_le_one.trans hl))
  change _ ≤ 1/L*L at h4
  rw [one_div,inv_mul_cancel₀ (by linarith : L ≠ 0),← one_div] at h4
  unfold f at hh
  linarith only [hh,hv,h4]

theorem regular_starts (s : Invariant μ) (hd : 0 < d) (hd' : d ≤ 1) (he : 2+d ≤ p)
    (hs : ∀ i, ∃ a ≤ C, HasSum (fun x => μ.w x * |slope i x| ^ p) a) (M : ℕ) :
    ∃ L, ∀ H [NeZero H], L ≤ H → Regular (start H n) M d (C+3) := by
  have ht : ∀ᶠ k in atTop, ∀ j : Fin (M+1), ∀ i,
      after (start (k+1) n) j.val (moment d i) ≤ C+3 :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => usable s hd hd' he i (hs i) j
  obtain ⟨L,hL⟩ := eventually_atTop.1 ht
  refine ⟨L+1,?_⟩
  intro H inst hH j hj i
  cases H with
  | zero => omega
  | succ k => exact hL k (by omega) ⟨j,by omega⟩ i

end
end RingGap.Sharp
