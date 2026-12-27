import ValleyTest
import Cesaro

namespace RingGap.Valley
noncomputable section
open Finset
open scoped Fin.NatCast
variable {n H : ℕ} [NeZero n] [NeZero H] {K c : ℝ}

def far (i : Fin n) (d : ℕ) (b : Bool) (K c : ℝ) (x : State n) :=
  if K ≤ |c*area i d b x| then (1:ℝ) else 0

theorem drift (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool) (x : State n)
    (hk : 2 ≤ K) (hc : 0 ≤ c) (hd : c*d ≤ 1) :
    (n:ℝ) * (P (potential i d b K c) x - potential i d b K c x) +
      c*K*pairEvent i d b (4*K) x ≤
      16*pairEvent i d b (K/2) x + c*K*far i d b K c x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have kp : 0 < K := by linarith
  obtain ⟨j,hj,hj'⟩ := active i d b x
  by_cases hx : K/2 < depth i d b x
  · obtain ⟨r,hr,hr'⟩ := tangent i d b x K c
    have rp : 0 ≤ r ∧ r ≤ c := by rcases hr with h|⟨h,_⟩ <;> rw [h] <;> simp [hc]
    have hr2 := pow_le_pow_left₀ (mul_nonneg rp.1 (Nat.cast_nonneg (α := ℝ) d))
      ((mul_le_mul_of_nonneg_right rp.2 (Nat.cast_nonneg d)).trans hd) 2
    rw [mul_pow,one_pow] at hr2
    have h := (jobs n).mono fun a => score_step i d b x K c hj hj' hr' (update x a)
    rw [Avg.add,Avg.add,Avg.add,Avg.const,Avg.scale,Avg.scale,Avg.scale,
      Avg.add,Avg.scale] at h
    have hx' : 0 < depth i d b x := by linarith
    have ht := tilt_drift hn j x (hj ▸ hx')
    have ha := area_drift hn i d b x (lt_min_iff.mp hx').1 (lt_min_iff.mp hx').2
    have hv := (le_div_iff₀ np).mp (tilt_noise hn j x)
    have hp := penalty (z := depth i d b x) (h := area i d b x) kp hc hr
    change c*K*pairEvent i d b (4*K) x ≤
      2*plus (2*K) (score i d b K c x)*r + c*K*far i d b K c x at hp
    rw [P_eq,show pairEvent i d b (K/2) x = 1 from ite_eq_left hx]
    have hz := plus_pos (2*K) (score i d b K c x)
    linarith only [mul_le_mul_of_nonneg_left h np.le,hp,hv,hr2,
      mul_le_mul_of_nonneg_left ht (mul_nonneg np.le hz),
      mul_le_mul_of_nonneg_left ha (mul_nonneg rp.1 hz),
      mul_le_mul_of_nonneg_left (area_noise hn i d b x) (sq_nonneg r)]
  · have h0 : pairEvent i d b (4*K) x = 0 := ite_eq_right (by linarith)
    have hw : 0 ≤ c*K*far i d b K c x := by unfold far; split <;> positivity
    have h : P (potential i d b K c) x ≤ 0 := by
      rw [P_eq]
      apply Avg.le
      intro a
      have hz : score i d b K c (update x a) ≤ 2*K := by
        unfold score
        linarith only [hk,hx,hj,hj' (update x a),(abs_le.mp (tilt_change j a x)).2,
          min_le_right (c*area i d b (update x a)) K]
      simp [potential,plus,sub_nonpos.mpr hz]
    rw [h0,show pairEvent i d b (K/2) x = 0 from ite_eq_right hx]
    have ht : 0 ≤ potential i d b K c x := sq_nonneg _
    linarith only [hw,mul_nonpos_of_nonneg_of_nonpos np.le (sub_nonpos.mpr (h.trans ht))]

theorem positive_drift (f : State n → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : f 0 = 0) :
    0 ≤ start H n (fun x => n * (P f x - f x)) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast NeZero.pos H
  rw [Avg.scale,Avg.sub]
  apply mul_nonneg (Nat.cast_nonneg _)
  have h := shift_cost (n := n) H f 1
  rw [sum_range_one,sum_range_one,add_zero] at h
  change after (start H n) 1 f - start H n f = (chain H (0 : State n) f - f 0)/H at h
  rw [hz,sub_zero,after_eq] at h
  simp only [chain_eq 1,Function.iterate_one] at h
  rw [h]
  exact div_nonneg (Avg.ge _ hf) hp.le

theorem recurrence (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool)
    (hk : 2 ≤ K) (hc : 0 ≤ c) (hd : c*d ≤ 1) :
    c*K*start H n (pairEvent i d b (4*K)) ≤
      16*start H n (pairEvent i d b (K/2)) + c*K*start H n (far i d b K c) := by
  have h := (start H n).mono fun x => drift hn i d b x hk hc hd
  rw [Avg.add,Avg.add,Avg.scale (start H n) (c*K),Avg.scale (start H n) 16,
    Avg.scale (start H n) (c*K)] at h
  refine le_trans (le_add_of_nonneg_left (positive_drift _ (fun _ => sq_nonneg _) ?_)) h
  simp [plus,score,depth,tilt,area,load,max_eq_right (by linarith : -(2*K) ≤ 0),
    min_eq_left (by linarith : 0 ≤ K)]

end
end RingGap.Valley
