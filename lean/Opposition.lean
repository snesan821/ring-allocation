import AreaTail

namespace RingGap.Valley
noncomputable section
open Finset Filter
variable {n H : ℕ} [NeZero n] [NeZero H] {t : ℝ}

theorem iterate_step {a b w t u q : ℝ} (hp : 0 ≤ t) (ht : t/2 ≤ u)
    (hq : 0 ≤ q) (hb : 0 ≤ b)
    (h : u*a ≤ 16*b + u*w) :
    t*q*a ≤ 32*(q*b) + t*q*w := by
  rcases le_total a w with h'|h'
  · exact (mul_le_mul_of_nonneg_left h' (mul_nonneg hp hq)).trans
      (le_add_of_nonneg_left (by positivity))
  · have h1 : t*a ≤ 32*b + t*w := by
      linarith only [h,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h')]
    linarith only [mul_le_mul_of_nonneg_left h1 hq]

theorem iterate (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool)
    (ht : 1 ≤ t) (hd : (d:ℝ) ≤ t) (h : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊)
    (m : ℕ) (hm : m ≤ 72) :
    t^m * start H n (pairEvent i d b (4*(8^(m+1)*t^20))) ≤ 64^m*10^34 := by
  have hp : 0 < t := by linarith
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    apply Avg.le
    intro x
    unfold pairEvent
    split <;> norm_num
  | succ m ih =>
    let K := 8^(m+1+1)*t^20
    have he : (8:ℝ) ≤ 8^(m+1+1) := le_self_pow₀ (by norm_num) (by omega)
    have ht' : 1 ≤ t^20 := one_le_pow₀ ht
    have hk : 8*t^20 ≤ K := mul_le_mul_of_nonneg_right he (by positivity)
    have hs : t/2 ≤ scale t * K := by
      rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [hk,ht']
    have hh := recurrence (H := H) hn i d b (show 2 ≤ K by linarith)
      (by unfold scale; positivity) (scale_le ht d hd)
    have hw : 0 ≤ start H n (far i d b K (scale t)) :=
      Avg.ge _ fun x => by unfold far; split <;> norm_num
    have hu := far_cost hn i d b ht hd (show t^20 ≤ K by linarith) h
    have hv := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hm) hw).trans hu
    have ha := iterate_step (q := t^m) (by linarith : 0 ≤ t) hs
      (by positivity) (by exact Avg.ge _ fun x => by unfold pairEvent; split <;> norm_num) hh
    rw [show K/2 = 4*(8^(m+1)*t^20) by unfold K; rw [pow_succ (8:ℝ) (m+1)]; ring] at ha
    rw [pow_succ' t] at hv ⊢
    rw [pow_succ (64:ℝ)]
    change t*t^m*start H n (pairEvent i d b (4*K)) ≤ _
    linarith only [ha,ih (by omega),hv,show (1:ℝ) ≤ 64^m from one_le_pow₀ (by norm_num)]

def level (t : ℝ) := 4*(8^73*t^20)
def coefficient : ℝ := 64^72*10^34

theorem pair_bound (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool)
    (ht : 1 ≤ t) (hd : (d:ℝ) ≤ t) (h : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    t^72 * start H n (pairEvent i d b (level t)) ≤ coefficient :=
  iterate hn i d b ht hd h 72 le_rfl

end
end RingGap.Valley
