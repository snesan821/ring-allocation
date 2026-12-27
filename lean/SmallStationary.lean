import SmallDrift
import Weights

namespace RingGap.Small
noncomputable section
open Fit
variable {n : ℕ} [NeZero n] {b e : ℝ} {U : State n → ℝ}

theorem test (hb : 4 ≤ b) (he : 0 < e) (i : Fin n) (h : Test 1 U) :
    Test (ceilingCost b e) (tested b e i U) := by
  constructor
  · exact fun x => mul_nonneg (h.pos x) (bounds hb he _).1
  · intro x
    exact (mul_le_mul_of_nonneg_right (h.bound x) (bounds hb he _).1).trans
      (by rw [one_mul]; exact (bounds hb he _).2)
  · intro x c
    unfold tested
    rw [h.shifts]
    simp [diff]

private theorem vanish {B : ℝ} {f : State n → ℝ} {μ : Weights (State n)}
    (inv : Invariant μ) (hf : Test B f) : HasSum (fun x => μ.w x * gen f x) 0 := by
  have h := (((μ.sums hf.step.pos hf.step.bound).hasSum.sub
    (μ.sums hf.pos hf.bound).hasSum).mul_left (n:ℝ))
  change HasSum _ ((n:ℝ) * (μ.mean (P f) - μ.mean f)) at h
  rw [inv B f hf,sub_self,mul_zero] at h
  exact h.congr_fun fun x => by simp only [gen]; ring

def budget (b e : ℝ) (i : Fin n) (U d : State n → ℝ) (x : State n) :=
  ceilingCost b e * |gen U x| + e * U x + (3*b/2)*(nearby i x*U x + 8*d x)

/-- One stationary edge. The envelope d may vanish whenever the cutoff
is unchanged by all jobs. Its mean can therefore include a rarity factor. -/
theorem stationary (hn : 3 ≤ n) (hb : 4 ≤ b) (he : 0 < e) (he' : e ≤ 1)
    (i : Fin n) (h : Test 1 U) (d : State n → ℝ) (h1 : ∀ x, d x ≤ 1)
    (hd : ∀ x v, |U (addJob x v) - U x| ≤ d x) {μ : Weights (State n)} (inv : Invariant μ) :
    μ.mean (fun x => U x * markSmall b i x) ≤ μ.mean (budget b e i U d) := by
  have hb' : 0 < b := by linarith
  have hc : 0 ≤ ceilingCost b e := by unfold ceilingCost; positivity
  have sides (x : State n) : 0 ≤ nearby i x ∧ nearby i x ≤ 8 := by
    have ha : 0 ≤ deficit x (i-1) ∧ deficit x (i-1) ≤ 2 := pref_limits _ _
    have hu : 0 ≤ deficit x i ∧ deficit x i ≤ 2 := pref_limits _ _
    have hv : 0 ≤ deficit x (i+1) ∧ deficit x (i+1) ≤ 2 := pref_limits _ _
    unfold nearby
    constructor <;> linarith
  have hs : Summable (fun x => μ.w x * budget b e i U d x) := by
    apply μ.sums (B := ceilingCost b e * n + e + 3*b/2 * 16)
    · intro x
      have := (sides x).1
      have := h.pos x
      have := (abs_nonneg _).trans (hd x i)
      unfold budget
      positivity
    intro x
    have hgen : |gen U x| ≤ (n:ℝ) := by
      rw [gen,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_of_le_one_right (by positivity)
      exact abs_le.mpr ⟨by linarith [h.step.pos x,h.bound x],
        by linarith [h.step.bound x,h.pos x]⟩
    have hnear := mul_le_mul (sides x).2 (h.bound x) (h.pos x) (by norm_num)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgen hc)
      (mul_le_of_le_one_right he.le (h.bound x)))
      (mul_le_mul_of_nonneg_left (by linarith [h1 x]) (by positivity))
  have ht := (vanish inv (test hb he i h)).add hs.hasSum
  rw [zero_add] at ht
  have hl : Summable (fun x => μ.w x * (U x * markSmall b i x)) := by
    apply μ.sums (B := 1)
    · intro x
      unfold markSmall
      split <;> simp [h.pos]
    intro x
    unfold markSmall
    split <;> simp [h.bound]
  rw [Weights.mean,Weights.mean,← ht.tsum_eq]
  apply hl.tsum_le_tsum _ ht.summable
  intro x
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (μ.pos x)
  unfold budget
  linarith only [local_bound hn hb he he' i x U (h.pos x) (hd x)]

end
end RingGap.Small
