import DyadicTree

namespace RingGap.Sharp
noncomputable section
open Finset Real
variable {n J M : ℕ} [NeZero n] {d C : ℝ} {E : Avg (State n)}

def steep (x : State n) := univ.sup' univ_nonempty fun i => |slope i x|

theorem steep_covers (x : State n) (i : Fin n) : |slope i x| ≤ steep x :=
  le_sup' (fun i => |slope i x|) (mem_univ i)

theorem steep_pos (x : State n) : 0 ≤ steep x := (abs_nonneg _).trans (steep_covers x 0)

theorem steep_cut (hd : 0 < d) {L : ℝ} (hl : 1 ≤ L) (x : State n) :
    L^d * steep x^2 ≤ L^d * L^2 + ∑ i, moment d i x := by
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hq (i) : 0 ≤ moment d i x := rpow_nonneg (abs_nonneg _) _
  rcases le_total (steep x) L with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (steep_pos x) h 2) (by positivity)) (sum_nonneg fun i _ => hq i)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |slope i x|)
  change steep x = |slope i x| at hi
  rw [hi] at h ⊢
  refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
    (single_le_sum (fun i _ => hq i) (mem_univ i)))
  rw [moment,rpow_add (hp.trans_le h),rpow_two,mul_comm]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le h hd.le) (sq_nonneg _)

theorem Regular.steep_bound (hs : Regular E M d C) (hd : 0 < d)
    {m : ℕ} (hm : m ≤ M) {L : ℝ} (hl : 1 ≤ L) :
    L^d * after E m (fun x => steep x^2) ≤ L^d * L^2 + n*C := by
  have he := (after E m).mono (steep_cut hd hl)
  rw [Avg.scale,Avg.add,Avg.const,Avg.sum] at he
  have ht := sum_le_sum (s := univ) fun i _ => hs m hm i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact he.trans (add_le_add le_rfl ht)

theorem maximum_slope (hd : 0 < d) (hd' : d ≤ 1) (hc : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) [NeZero n] (J M : ℕ) (E : Avg (State n)),
      2^J ≤ 2*n → Regular E M d C → ∀ m ≤ M,
        ((J:ℝ)+1)^12 * after E m (fun x => steep x^2) ≤ A*n := by
  obtain ⟨P,hP,hp⟩ := poly_exp 12 (one_lt_rpow (by norm_num : (1:ℝ) < 2) hd)
  refine ⟨4^12*P*(2+C),one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hP) (by linarith only [hc]),?_⟩
  intro n inst J M E hJ hs m hm
  let t := J/4
  let L := (2:ℝ)^t
  have hl : 1 ≤ L := one_le_pow₀ (by norm_num)
  have he : ((J:ℝ)+1)^12 ≤ 4^12*P*L^d := by
    have ht : (J:ℝ)+1 ≤ 4*((t:ℝ)+1) := by
      exact_mod_cast (show J+1 ≤ 4*(t+1) by unfold t; omega)
    refine (pow_le_pow_left₀ (by positivity) ht 12).trans ?_
    have hu := hp t
    rw [← rpow_mul_natCast (by norm_num),mul_comm d,rpow_natCast_mul (by norm_num)] at hu
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hL : L^d * L^2 ≤ 2*n := by
    have hv := rpow_le_rpow_of_exponent_le hl hd'
    rw [rpow_one] at hv
    have hw : L^3 ≤ 2*n := by
      unfold L
      rw [← pow_mul]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show t*3 ≤ J by unfold t; omega)).trans hJ
    linarith only [hw,mul_le_mul_of_nonneg_right hv (sq_nonneg L)]
  have hp' := zero_le_one.trans hP
  linarith only [mul_le_mul_of_nonneg_right he ((after E m).ge fun x => sq_nonneg (steep x)),
    mul_le_mul_of_nonneg_left (hs.steep_bound hd hm hl) hp',mul_le_mul_of_nonneg_left hL hp']

end
end RingGap.Sharp
