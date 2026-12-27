import SiblingArc

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n l j M m : ℕ} [NeZero n] {E : Avg (State n)} {C : ℝ}

def variance (l k : ℕ) (x : State n) :=
  (1/(2*n:ℝ))*history k x (fun t =>
    128*modulus (arcLength n l) t.1 + (8/(l:ℝ)^2)*peak t.1)

theorem valid (hn : 3 ≤ n) (hl : 0 < l) (u : Fin n) :
    Allowed (variance l) (sibling u l) := by
  have h := sibling_norm u hl
  refine ⟨h,fun k x => ?_⟩
  have hr : arcLength n l ≤ 2*n := min_le_left _ _
  have ht := Lift.jump_bound hn k x (sibling u l) (sibling_total u l) (by linarith only [h])
    (fun t => modulus (arcLength n l) t.1) (fun t => peak t.1) (fun _ => modulus_pos _ _)
    (fun t => ⟨(u-1,false),column_peak _ _,fun i hi => column_modulus hn hr _
      (chosen_arc hl u t.2 i hi)⟩)
  rw [variance,one_div,inv_mul_eq_div]
  refine ht.trans (div_le_div_of_nonneg_right (Avg.mono _ ?_) (by positivity))
  intro t
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (peak_pos _))
  have hp : 0 ≤ Lift.TV (sibling u l) := sum_nonneg fun _ _ => abs_nonneg _
  have he := pow_le_pow_left₀ hp (sibling_tv u hl) 2
  rw [div_pow] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def tally (E : Avg (State n)) (m : ℕ) (f : List (State n) → ℝ) :=
  ∑ s ∈ range m, block E m s (fun t => f t.1)

theorem variance_total (E : Avg (State n)) (l m : ℕ) :
    E (cost (variance l) m) = (1/(2*n:ℝ))*
      (128*tally E m (modulus (arcLength n l)) + 8/(l:ℝ)^2*tally E m peak) := by
  change E (fun x => cost (variance l) m x) = _
  simp only [cost_sum,Avg.sum]
  unfold variance
  simp only [Avg.scale,Avg.add,tally,mul_sum,← sum_add_distrib]
  rfl

theorem Budget.level (hb : Budget E M C) (hm : m ≤ M) (hj : 2^j ≤ 2*n)
    (hr : arcLength n l * (2:ℝ)^j ≤ 8*n) (hl : 0 < l)
    (hh : ((j:ℝ)+1)^4 ≤ l) :
    ((j:ℝ)+1)^8 * E (cost (variance l) m) ≤ 68*C*n := by
  have hn := NeZero.pos n
  have hu : ((j:ℝ)+1)^8*tally E m (modulus (arcLength n l)) ≤ C*(n:ℝ)^2 :=
    hb _ _ (.localArc (min_le_left _ _) hr) hj _ hm
  have hv : tally E m peak ≤ C*(n:ℝ)^2 := by
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul,tally] using
      hb _ _ .global (by rw [pow_zero]; omega) _ hm
  have hp : 0 ≤ tally E m peak := sum_nonneg fun _ _ => Avg.ge _ fun _ => peak_pos _
  have he : ((j:ℝ)+1)^8*(8/(l:ℝ)^2)*tally E m peak ≤ 8*tally E m peak := by
    refine mul_le_mul_of_nonneg_right ?_ hp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hh 2]
  rw [variance_total,mul_left_comm,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [he,hu,hv]

end
end RingGap.Sharp
