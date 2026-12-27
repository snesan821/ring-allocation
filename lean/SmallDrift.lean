import SlopeTest
import FitDrift

namespace RingGap.Small
noncomputable section
open Finset Fit
variable {n : ℕ} [NeZero n] {b e : ℝ}

def diff (i : Fin n) (x : State n) := x i - x (i+1)

def markSmall (b : ℝ) (i : Fin n) (x : State n) : ℝ :=
  if ((diff i x).natAbs:ℝ) ≤ b then 1 else 0

def tested (b e : ℝ) (i : Fin n) (U : State n → ℝ) (x : State n) :=
  U x * probe b e (diff i x)

def gen (U : State n → ℝ) (x : State n) := n * (P U x - U x)

def nearby (i : Fin n) (x : State n) := deficit x (i-1) + 2*deficit x i + deficit x (i+1)

private theorem cost (hn : 3 ≤ n) (hb : 4 ≤ b) (i : Fin n) (x : State n)
    {s t d m : ℝ} (hs : 0 ≤ s) (hd : |t-s| ≤ d) (hm : |m| ≤ 3*b) :
    2*s*m ≤ rate x i*t*m + 3*b*((deficit x (i-1)+deficit x i)*s + 4*d) := by
  have hrate : rate x i = 2 - deficit x (i-1) + deficit x i := by
    rw [rate_eq hn]
    unfold deficit
    rw [sub_add_cancel]
    have h : pref (x i) (x (i-1)) + pref (x (i-1)) (x i) = 2 := by
      unfold pref
      split_ifs <;> first | norm_num1; done | omega
    linarith
  have h1 : 0 ≤ deficit x (i-1) ∧ deficit x (i-1) ≤ 2 := pref_limits _ _
  have h2 : 0 ≤ deficit x i ∧ deficit x i ≤ 2 := pref_limits _ _
  have hr : rate x i ≤ 4 := by linarith
  have ha : |2-rate x i| ≤ deficit x (i-1)+deficit x i := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc : |2*s-rate x i*t| ≤ (deficit x (i-1)+deficit x i)*s + 4*d := by
    rw [show 2*s-rate x i*t = (2-rate x i)*s - rate x i*(t-s) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (rate_pos _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_right ha hs)
      (mul_le_mul hr hd (abs_nonneg _) (by norm_num))
  have h := le_abs_self (m*(2*s-rate x i*t))
  rw [abs_mul] at h
  linarith only [h.trans (mul_le_mul hm hc (abs_nonneg _) (by linarith))]

theorem product (hn : 3 ≤ n) (i : Fin n) (x : State n) (U : State n → ℝ) (b e : ℝ) :
    2*(gen (tested b e i U) x - probe b e (diff i x)*gen U x) =
      rate x i * U (addJob x i) * (probe b e (diff i x + 1) - probe b e (diff i x)) +
      rate x (i+1) * U (addJob x (i+1)) * (probe b e (diff i x - 1) - probe b e (diff i x)) := by
  let f := fun j => U (addJob x j) * (probe b e (diff i (addJob x j)) - probe b e (diff i x))
  have hu : jobs n (fun a => f (pick x a)) =
      P (tested b e i U) x - probe b e (diff i x)*P U x := by
    rw [P_eq,P_eq,← Avg.scale,← Avg.sub]
    exact Avg.eq _ fun a => by unfold f tested update; ring
  have he (j : Fin n) : rate x j * f j =
      (if i = j then rate x i * U (addJob x i) * (probe b e (diff i x + 1) - probe b e (diff i x)) else 0) +
      (if i+1 = j then rate x (i+1) * U (addJob x (i+1)) * (probe b e (diff i x - 1) - probe b e (diff i x)) else 0) := by
    by_cases h : i = j
    · subst j
      have hz : diff i (addJob x i) = diff i x + 1 := by
        simp [diff,addJob,next_ne hn]; ring
      simp [f,hz,next_ne hn,mul_assoc]
    by_cases h' : i+1 = j
    · subst j
      have hz : diff i (addJob x (i+1)) = diff i x - 1 := by
        simp [diff,addJob,h]; ring
      simp [f,hz,h,mul_assoc]
    simp [f,diff,addJob,h,h']
  have hr := jobs_rate x f
  simp only [hu,he,sum_add_distrib] at hr
  simp at hr
  unfold gen
  rw [← hr]
  unfold tested
  ring

theorem local_bound (hn : 3 ≤ n) (hb : 4 ≤ b) (he : 0 < e) (he' : e ≤ 1)
    (i : Fin n) (x : State n) (U : State n → ℝ) {d : ℝ} (h : 0 ≤ U x)
    (hd : ∀ v, |U (addJob x v)-U x| ≤ d) :
    U x * markSmall b i x ≤ gen (tested b e i U) x + ceilingCost b e * |gen U x| +
      e * U x + (3*b/2)*(nearby i x*U x + 8*d) := by
  have h1 := cost hn hb i x h (hd i) (lipschitz hb he (Or.inl (rfl : diff i x+1 = _)))
  have h2 := cost hn hb (i+1) x h (hd (i+1)) (lipschitz hb he (Or.inr (rfl : diff i x-1 = _)))
  rw [add_sub_cancel_right] at h2
  have hm := mul_le_mul_of_nonneg_left (curvature hb he he' (diff i x)) h
  have ht := bounds hb he (diff i x)
  have hp := (mul_le_mul_of_nonneg_left (neg_le_abs (gen U x)) ht.1).trans
    (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  unfold markSmall nearby
  linarith only [hm,h1,h2,hp,product hn i x U b e]

end
end RingGap.Small
