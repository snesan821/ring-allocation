import Prediction

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

theorem half_moment (m : ℕ) : count (2*m) (fun k => |(k:ℝ)-m|) ≤ sqrt m := by
  let E := count (2*m)
  have eq (i : ℕ) : (2*(i:ℝ)-((2*m:ℕ):ℝ))^2 = 4*|(i:ℝ)-m|^2 := by
    rw [sq_abs]
    push_cast
    ring
  have h := count_sq (2*m)
  rw [E.eq eq,Avg.scale,Nat.cast_mul,Nat.cast_ofNat] at h
  have h1 := E.sq (fun k => |(k:ℝ)-m|)
  apply le_sqrt_of_sq_le
  change (E (fun k => |(k:ℝ)-m|))^2 ≤ m
  linarith only [h,h1,Nat.cast_nonneg (α := ℝ) m]

theorem slow_variance (hn : 3 ≤ n) {H : ℕ} [NeZero H] {m : ℕ} (hm : m ≤ H)
    {B : ℝ} (hb : 1 ≤ B) (h : ∀ k ≤ 2*m, forwardTime (start H n) k B) :
    start H n (fun x => noise (slow (2*m) x)) ≤ 80003*sqrt B*sqrt m := by
  let E := start H n
  let err (x y : State n) := norm2 (Z y - predict m x)
  have h0 (x : State n) : noise (slow (2*m) x) ≤ slow (2*m) x (err x) := by
    unfold err
    rw [prediction]
    exact le_add_of_nonneg_right (norm2_pos _)
  have h1 := E.mono h0
  simp only [slow_eq] at h1
  rw [count_average E _ (fun k x => chain k x (err x))] at h1
  have h2 (k : ℕ) (hk : k ≤ 2*m) :
      E (fun x => chain k x (err x)) ≤ 80000*sqrt B*sqrt m + 3*|(k:ℝ)-m| := by
    simp only [err,prediction,Avg.add]
    refine add_le_add ?_ (pred_avg_abs k m hm)
    have ha := (E.mono (noise_bound k)).trans (sum_forward hn hb (h k hk))
    have hs : sqrt k ≤ 2*sqrt m := by
      have hk' : (k:ℝ) ≤ 2*m := by exact_mod_cast hk
      nlinarith only [hk',sq_sqrt (Nat.cast_nonneg k),sq_sqrt (Nat.cast_nonneg m),
        Nat.cast_nonneg (α := ℝ) m,sqrt_nonneg m,sqrt_nonneg k]
    linarith only [ha,mul_le_mul_of_nonneg_left hs (sqrt_nonneg B)]
  have ht := h1.trans (count_mono _ h2)
  rw [Avg.add,Avg.const,Avg.scale] at ht
  have hu : 1 ≤ sqrt B := by simpa using sqrt_le_sqrt hb
  unfold E at ht
  linarith only [ht,half_moment m,mul_le_mul_of_nonneg_right hu (sqrt_nonneg m)]

theorem slow_from_tails (hn : 3 ≤ n) {H M : ℕ} [NeZero H] {A : ℝ}
    (hH : M ≤ H) (ha : 1 ≤ A) (ht : TailBound (start H n) M A)
    {m : ℕ} (hm : 2*m ≤ M) :
    start H n (fun x => noise (slow (2*m) x)) ≤ 80003*sqrt (262145*n*A*logT n M)*sqrt m := by
  have hb : 1 ≤ (n:ℝ)*A*logT n M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos n) ha) (logT_one n M)
  exact slow_variance hn (by omega) (by linarith only [hb])
    fun k hk => (both_cost hn ha ht k (hk.trans hm)).1

end
end RingGap
