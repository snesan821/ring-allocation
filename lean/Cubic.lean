import Energy

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem cubic_remainder {w u : ℝ} (hw : 1 ≤ w) (hu : (u-w)^2 ≤ 10*w) :
    u^3 ≤ w^3 + 3*w^2*(u-w) + 70*w^2 := by
  have h1 : 0 ≤ w := by linarith
  have h2 : u-w ≤ 4*w := by
    by_contra! ht
    have := pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (u-w)),
    mul_le_mul_of_nonneg_left hu h1]

theorem energy_cube (x : State n) :
    chain 1 x (fun y => loadEnergy y ^ 3) ≤ loadEnergy x ^ 3 + 10^8 * (n:ℝ)^6 - loadEnergy x ^ 2 := by
  have ht : chain 1 x (fun y => loadEnergy y ^ 3) ≤ chain 1 x (fun y =>
      loadEnergy x ^ 3 + 3 * loadEnergy x ^ 2 * (loadEnergy y - loadEnergy x) + 70 * loadEnergy x ^ 2) :=
    (jobs n).mono fun a => cubic_remainder (energy_one x) (energy_jump x a)
  rw [Avg.add,Avg.add,Avg.const,Avg.const,Avg.scale,Avg.sub,Avg.const] at ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  by_cases h : 25*(n:ℝ) ≤ variation x
  · have hl : chain 1 x loadEnergy - loadEnergy x ≤ -24 := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [h,energy_step x]
    linarith only [ht,mul_le_mul_of_nonneg_left hl (sq_nonneg (loadEnergy x)),
      sq_nonneg (loadEnergy x),pow_nonneg hp.le 6]
  have hl : chain 1 x loadEnergy - loadEnergy x ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [energy_step x,gap_variation x,gap_nonneg x]
  have hg : gap2 x ≤ (25*(n:ℝ))^2 :=
    pow_le_pow_left₀ (gap_nonneg x) ((gap_variation x).trans (le_of_not_ge h)) _
  have he : loadEnergy x ≤ 626*(n:ℝ)^3 := by
    have hh : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast NeZero.pos n)
    linarith only [hh,energy_upper x,mul_le_mul_of_nonneg_left hg hp.le]
  have hw := pow_le_pow_left₀ (zero_le_one.trans (energy_one x)) he 2
  linarith only [ht,mul_le_mul_of_nonneg_left hl (sq_nonneg (loadEnergy x)),hw,pow_nonneg hp.le 6]

theorem cube_sum (m : ℕ) :
    ∑ i ∈ range m, chain i (0 : State n) (fun y => loadEnergy y ^ 2) ≤
      1 + m * (10^8 * (n:ℝ)^6) - chain m (0 : State n) (fun y => loadEnergy y ^ 3) := by
  induction m with
  | zero =>
    change ∑ _ ∈ range 0, _ ≤ 1 + (0:ℕ) * _ - loadEnergy (0 : State n) ^ 3
    simp [loadEnergy,norm2,Z,load,mass]
  | succ m ih =>
    have h := (chain m (0 : State n)).mono energy_cube
    rw [Avg.sub,Avg.add,Avg.const,← compose] at h
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [h,ih]

theorem fourth_sum (m : ℕ) :
    ∑ i ∈ range m, chain i (0 : State n) (fun y => gap2 y ^ 2) ≤
      16 * (1 + m * (10^8 * (n:ℝ)^6)) := by
  have ht (x : State n) : gap2 x ^ 2 ≤ 16 * loadEnergy x ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg _) (energy_gap x) 2
    linarith only [hh]
  have hs := sum_le_sum (s := range m) fun i _ => (chain i 0).mono ht
  simp only [Avg.scale,← mul_sum] at hs
  have he : 0 ≤ chain m (0 : State n) (fun y => loadEnergy y ^ 3) :=
    Avg.ge _ fun y => pow_nonneg (zero_le_one.trans (energy_one _)) _
  linarith only [he,hs,cube_sum (n := n) m]

end
end RingGap
