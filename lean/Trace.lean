import Idle

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem trace_pos (xs : List (State n)) : 0 ≤ traceE xs :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem trace_bound (xs : List (State n)) : traceE xs ≤ 2*n := by
  have h := sum_le_sum (s := univ) fun i _ => ((law_delta i).pass xs).energy_le
  simpa [traceE,mul_comm] using h

theorem radius (D : ℝ) (hd : 1 ≤ D) :
    ∃ R : ℕ, 0 < R ∧ R ≤ 2*n ∧ (R:ℝ) ≤ 2*D ∧ 1/(R:ℝ)-flat n ≤ 1/D := by
  have hp := NeZero.pos n
  have hpos : 0 < D := by linarith
  refine ⟨min ⌈D⌉₊ (2*n), lt_min (Nat.ceil_pos.mpr hpos) (by omega), min_le_right _ _, ?_, ?_⟩
  · rw [Nat.cast_min]
    exact (min_le_left _ _).trans (by linarith [Nat.ceil_lt_add_one hpos.le])
  · rcases le_total ⌈D⌉₊ (2*n) with h|h
    · rw [min_eq_left h]
      exact (sub_le_self _ (by unfold flat; positivity)).trans (one_div_le_one_div_of_le hpos (Nat.le_ceil _))
    · rw [min_eq_right h, Nat.cast_mul, Nat.cast_ofNat,flat,sub_self]
      positivity

private theorem merge {N u v D A B C F G : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (hN : 0 ≤ N) (hD : 0 < D)
    (h1 : u ≤ v) (h2 : v ≤ 2*u) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : A+B ≤ C)
    (old : u^2*F ≤ 32*N*(u^2/D+u) + 2048*D*A)
    (step : v^2*G ≤ v^2/64*F + N*(v^2*(1/D) + 2*v*(v/D+1)) + 258*D*B) :
    (u+v)^2*G ≤ 32*N*((u+v)^2/D+(u+v)) + 2048*D*C := by
  have h3 : (u+v)^2 ≤ 4*v^2 := by nlinarith
  have h4 : v^2 ≤ 4*u^2 := by nlinarith
  have h5 : 0 ≤ N/D := by positivity
  simp only [div_eq_mul_inv] at old step h5 ⊢
  linarith only [step,old,mul_le_mul_of_nonneg_right h3 hg,
    mul_le_mul_of_nonneg_right h4 hf, mul_le_mul_of_nonneg_left hc hD.le,
    mul_nonneg hD.le ha,mul_nonneg hD.le hb,mul_nonneg hN hu,mul_nonneg hN hv.le,
    mul_nonneg h5 (sq_nonneg u),mul_nonneg h5 (sq_nonneg v),mul_nonneg h5 (mul_nonneg hu hv.le)]

theorem forward_decay (hn : 3 ≤ n) (xs : List (State n)) (D : ℝ) (hd : 1 ≤ D) :
    (xs.length:ℝ)^2 * traceE xs ≤
      32*(2*n:ℝ)*((xs.length:ℝ)^2/D+xs.length) + 2048*D*idle xs 0 := by
  have hp : 0 < D := by linarith
  induction xs using WellFounded.induction (measure (fun l : List (State n) => l.length)).wf with
  | h xs ih =>
    by_cases h : xs.length < 2
    · have h0 := mul_nonneg hp.le (idle_pos xs)
      have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (div_nonneg (sq_nonneg (xs.length:ℝ)) hp.le)
      have h2 := trace_bound xs
      have h3 : xs.length = 0 ∨ xs.length = 1 := by omega
      rcases h3 with h3|h3 <;> rw [h3] at h1 ⊢ <;> push_cast at h1 ⊢ <;>
        linarith only [h0,h1,h2,Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨u,v,rfl,lt,hu,hv,hu'⟩ := halves xs (by omega)
    obtain ⟨R,hpR,hr,hr',hr''⟩ := radius (n := n) D hd
    have hv' : (0:ℝ) < v.length := by exact_mod_cast (show 0 < v.length by omega)
    rw [List.length_append,Nat.cast_add]
    apply merge (by positivity) hv' (by positivity) hp (by exact_mod_cast hu)
      (by exact_mod_cast (show v.length ≤ 2*u.length by omega)) (trace_pos u)
      (trace_pos _) (idle_pos u) (idle_pos v) (idle_join _ _ _ fun _ => le_rfl) (ih u lt)
    have hstep := trace_step hn u v _ _ hv'.le (div_pos hv' hp) hpR hr
    rw [← sq,show (v.length:ℝ)/(v.length/D) = D by field_simp] at hstep
    have h1 := mul_le_mul_of_nonneg_left hr'' (sq_nonneg (v.length:ℝ))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hstep,h2,mul_le_mul_of_nonneg_right hr' (idle_pos v)]

end
end RingGap
