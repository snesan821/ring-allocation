import Blocks

namespace RingGap
noncomputable section
open Finset Real

theorem harmonic_bound (m : ℕ) :
    ∑ k ∈ range m, (1:ℝ)/((k:ℝ)+1) ≤ 1 + log m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases h : m = 0
    · subst m; simp
    have hp : 0 < (m:ℝ) := by positivity
    have ha := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
    rw [log_div hp.ne' (by positivity)] at ha
    have he : (m:ℝ)/(m+1) + 1/(m+1) = 1 := by rw [← add_div,div_self (by positivity)]
    linarith

theorem sqrt_bound (m : ℕ) :
    ∑ k ∈ range m, (1:ℝ)/sqrt (k+1) ≤ 2*sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h : (1:ℝ)/sqrt (m+1) ≤ 2*(sqrt (m+1) - sqrt m) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_sqrt (Nat.cast_nonneg m),
        sq_sqrt (show (0:ℝ) ≤ m+1 by positivity),sq_nonneg (sqrt (m+1) - sqrt m)]
    linarith

variable {n : ℕ} [NeZero n]

theorem sum_reverse (hn : 3 ≤ n) {E : Avg (State n)} {m : ℕ} {B : ℝ}
    (hb : 1 ≤ B) (h : allowance E m B) :
    E (cost budget m) ≤ 32768 * B * (1 + log m) := by
  rw [budget_sum]
  have h1 := sum_le_sum (s := range m) fun k hk => block_reverse hn hb h k (mem_range.mp hk)
  simp only [div_eq_mul_inv,← mul_sum] at h1
  have h2 := harmonic_bound m
  simp only [one_div] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

private theorem tune {N k B F : ℝ} (hp : 0 < N) (hint : k = 0 ∨ 1 ≤ k) (hb : 1 ≤ B) (hf : F ≤ N)
    (step : ∀ D : ℝ, 1 ≤ D →
      k^2*F ≤ 32*N*(k^2/D+k) + 2048*D*(N*k*B)) :
    4*F/N ≤ 20000*sqrt B / sqrt (k+1) := by
  have hk : 0 ≤ k := by rcases hint with h|h <;> linarith
  have bp : 0 < B := by linarith
  have bs := sqrt_pos.mpr bp
  have ks : 0 < sqrt (k+1) := by positivity
  rw [div_le_div_iff₀ hp ks]
  by_cases hb' : k+1 ≤ B
  · linarith only [mul_le_mul_of_nonneg_right hf ks.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb') hp.le, mul_pos hp bs]
  have h1 : sqrt B ≤ sqrt (k+1) := sqrt_le_sqrt (by linarith)
  have h2 := step (sqrt (k+1)/sqrt B) ((one_le_div bs).mpr h1)
  have kp : 0 < k := by linarith
  rw [div_div_eq_mul_div] at h2
  have e : sqrt (k+1)/sqrt B*(N*k*B) = sqrt (k+1)*(N*k*sqrt B) := by
    field_simp
    rw [sq_sqrt bp.le]
  rw [mul_assoc 2048, e] at h2
  have ht : k^2 * F * sqrt (k+1) ≤
      32*N*(k^2 * sqrt B + k*sqrt (k+1)) + 2048*(k+1)*(N*k*sqrt B) := by
    apply le_trans (mul_le_mul_of_nonneg_right h2 ks.le)
    field_simp
    rw [sq_sqrt (show 0 ≤ k+1 by positivity)]
  have h3 : sqrt (k+1) ≤ k+1 := by nlinarith [sq_sqrt (show 0 ≤ k+1 by positivity)]
  have h4 : 1 ≤ sqrt B := by simpa using sqrt_le_sqrt hb
  have h5 : 1 ≤ k := by rcases hint with h|h <;> linarith
  have h6 : sqrt (k+1) ≤ 2*k*sqrt B :=
    (show sqrt (k+1) ≤ 2*k by linarith).trans (le_mul_of_one_le_right (by positivity) h4)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos kp)
  linarith only [ht,mul_le_mul_of_nonneg_left h6 (mul_pos hp kp).le,
    mul_le_mul_of_nonneg_right h5 (show 0 ≤ N*k*sqrt B by positivity),
    show 0 ≤ k^2*N*sqrt B by positivity]

theorem block_forward (hn : 3 ≤ n) {E : Avg (State n)} {m : ℕ} {B : ℝ}
    (hb : 1 ≤ B) (h : forwardTime E m B) (k : ℕ) (hk : k < m) :
    4 * block E m k (fun t => traceE t.1) / (2*n:ℝ) ≤ 20000*sqrt B/sqrt (k+1) := by
  have hp := NeZero.pos n
  refine tune (k := k) (N := 2*n) (by positivity) (by exact_mod_cast (show k = 0 ∨ 1 ≤ k by omega)) hb
    ((block E m k).le (fun t => trace_bound t.1)) ?_
  intro D hD
  have step := block_mono E m k (f := fun t => (k:ℝ)^2 * traceE t.1)
    (g := fun t => 32*(2*n:ℝ)*((k:ℝ)^2/D+k) + 2048*D*idle t.1 0) fun t ht => by
      simpa only [ht] using forward_decay hn t.1 D hD
  rw [Avg.scale, Avg.add, Avg.const, Avg.scale] at step
  exact step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h k hk) (by linarith)))

theorem sum_forward (hn : 3 ≤ n) {E : Avg (State n)} {m : ℕ} {B : ℝ}
    (hb : 1 ≤ B) (h : forwardTime E m B) :
    E (fun x => ∑ v, mse m x v) ≤ 40000 * sqrt B * sqrt m := by
  refine (E.mono (variance hn m)).trans ?_
  rw [total_sum]
  have h1 := sum_le_sum (s := range m) fun k hk => block_forward hn hb h k (mem_range.mp hk)
  simp only [div_eq_mul_inv,← mul_sum] at h1
  have h2 := sqrt_bound m
  simp only [one_div] at h2
  simp only [div_eq_mul_inv]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 20000 * sqrt B by positivity)]

end
end RingGap
