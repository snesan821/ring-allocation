import SquareSandwich

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open Real

theorem square_polynomial (hn : 3 ≤ n) {H : ℕ} [NeZero H] (long : Long n H (n^3100)) :
    ∃ m < n^3100, after (start H n) m gap2 ≤ 10^132*n*logN n^4 := by
  obtain ⟨m,hm,he⟩ := square_memory hn long.len
  obtain ⟨p,hp,h3,hp'⟩ := choose_power n
  refine ⟨m,hm,?_⟩
  have h1 := logN_one n
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have h4 : 1 ≤ 10^45*n*logN n^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h2)
      (one_le_pow₀ h1)
  have hu := sum_reverse hn h4 (polynomial_cost hn long m hm.le)
  have h5 : 1 + log m ≤ 3100 * logN n := by
    by_cases hz : m = 0
    · rw [hz,Nat.cast_zero,log_zero]
      linarith
    have : NeZero m := ⟨hz⟩
    exact (logN_mono hm.le).trans (horizon_log n)
  have ht := (start H n).mono (square_bound hn hp h3 m)
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,Avg.scale] at ht
  rw [after_eq]
  have hv : start H n (cost budget m) ≤ 10^55 * n * logN n ^ 3 := by
    have hh : 0 ≤ 32768 * (10^45*n*logN n^2) := by positivity
    linarith only [hu,mul_le_mul_of_nonneg_left h5 hh,
      show 0 ≤ (n:ℝ)*logN n^3 by positivity]
  have hb := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) p)).trans
    (mul_le_mul_of_nonneg_right hp' (by positivity))
  have hh : logN n ^ 2 ≤ (n:ℝ) * logN n ^ 4 := by
    exact (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) h2)
  linarith only [ht,he,hb,hh,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) hp' 2,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) h1) (Nat.cast_nonneg n)]

theorem flat_square (hn : 3 ≤ n) (k : ℕ) :
    P^[k] gap2 (0 : State n) ≤ 10^133*n*(1+log n)^4 := by
  obtain ⟨H,hH,long,hk⟩ := choose_length n (n^3100) k
  have : NeZero H := ⟨ne_of_gt hH⟩
  obtain ⟨m,_,hm⟩ := square_polynomial hn long
  have hh : k+k ≤ H := by
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    have ht : (k:ℝ)+k ≤ H := by
      linarith only [hk,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (n^3100)) (Nat.cast_nonneg n)]
    exact_mod_cast ht
  change _ ≤ _ * _ * logN n ^ 4
  linarith only [hm,start_square (n := n) hh m,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ logN n ^ 4 by positivity)]

/-- The stronger root mean square estimate (B), with an explicit constant. -/
theorem secondMoment (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    let U := 10^133*n*(1+log n)^4
    (∀ k : ℕ, P^[k] gap2 (0 : State n) ≤ U) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ a ≤ U, HasSum (fun k => poisson (n*t) k * P^[k] gap2 (0 : State n)) a) ∧
    (∀ μ : Weights (State n), Invariant μ ∨ ClockInvariant μ →
      ∃ a ≤ U, HasSum (fun x => μ.w x * gap2 x) a) := by
  refine ⟨flat_square hn,?_,?_⟩
  · intro t ht
    refine poisson_bound _ (by positivity) (fun k => ?_) (flat_square hn)
    rw [← chain_eq]
    exact Avg.ge _ fun _ => sq_nonneg _
  · intro μ h
    exact stationary_bound (h.elim id clock_iff.mp) gap2 (fun _ => sq_nonneg _)
      (fun x c => by rw [gap2,gap2,gap_shift]) (flat_square hn)

end
end RingGap
