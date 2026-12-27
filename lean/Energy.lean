import SmoothGap

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def loadEnergy (x : State n) := 1 + norm2 (Z x)

omit [NeZero n] in
theorem energy_one (x : State n) : 1 ≤ loadEnergy x := le_add_of_nonneg_right (norm2_pos _)

omit [NeZero n] in
theorem energy_coord (x : State n) (i : Fin n) : Z x i ^ 2 ≤ loadEnergy x :=
  (single_le_sum (f := fun j => Z x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem energy_gap (x : State n) : gap2 x ≤ 4 * loadEnergy x := by
  obtain ⟨i,j,h⟩ := gap_pair x
  have he : gap x = Z x i - Z x j := by rw [h,Z,Z]; ring
  rw [gap2,he]
  linarith only [energy_coord x i,energy_coord x j,sq_nonneg (Z x i + Z x j)]

theorem energy_upper (x : State n) : loadEnergy x ≤ 1 + n * gap2 x := by
  have ht (i : Fin n) : |Z x i| ≤ gap x := by
    have hh (a b) : Z x a - Z x b ≤ gap x := by
      rw [Z,Z,sub_sub_sub_cancel_right]
      exact pair_le_gap x a b
    have h1 := sum_le_sum (s := univ) fun j _ => hh i j
    have h2 := sum_le_sum (s := univ) fun j _ => hh j i
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z_zero] at h1 h2
    have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [h1,h2]
  have hs := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
  simp only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact add_le_add le_rfl hs

theorem energy_job (x : State n) (i : Fin n) :
    loadEnergy (addJob x i) - loadEnergy x = 1-1/(n:ℝ) + 2*Z x i := by
  have he := Z_shift x 0 i
  have hz : Z (0 : State n) = 0 := by ext; simp [Z,mass,load]
  simp only [distance,hz,sub_zero,Pi.zero_apply] at he
  unfold loadEnergy
  linarith only [he]

theorem energy_step (x : State n) :
    n * (chain 1 x loadEnergy - loadEnergy x) = (n:ℝ) - 1 - variation x := by
  rw [mul_sub,← Avg.scale]
  have he (y : State n) : n * loadEnergy y = (n:ℝ) + V y := by
    rw [loadEnergy,mul_add,mul_one,Z_sq]
  simp only [he,Avg.add,Avg.const,drift]
  ring

theorem energy_jump (x : State n) (a : Mark n) :
    (loadEnergy (update x a) - loadEnergy x)^2 ≤ 10 * loadEnergy x := by
  have ht : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by norm_num) (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)
      |>.trans (by norm_num))
  have hs := pow_le_pow_left₀ ht
    (sub_le_self (1:ℝ) (show 0 ≤ 1/(n:ℝ) by positivity)) 2
  rw [update,energy_job]
  linarith only [hs,energy_one x,energy_coord x (pick x a),
    sq_nonneg (1-1/(n:ℝ) - 2*Z x (pick x a))]

end
end RingGap
