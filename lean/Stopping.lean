import Obstacles

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def quadLoss (r d : ℝ) := r*d - d^2

theorem height_loss (hn : 3 ≤ n) (x : State n) (v u w : Fin n)
    (h : (u = v-1 ∧ w = v+1) ∨ (u = v+1 ∧ w = v-1)) (hu : x u < x v)
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ a, quadLoss r ((height (update x a) v u w : ℝ) - height x v u w)) ≤ -2 := by
  let s := if x v < x w then (1:ℝ) else 2
  have point (a : Mark n) :
      quadLoss r ((height (update x a) v u w : ℝ) - height x v u w) ≤
        r * (s * votes x v a - votes x u a) - votes x u a := by
    let d := (height (update x a) v u w : ℝ) - height x v u w
    have he : d ≤ s * votes x v a - votes x u a := by
      have h' := Int.cast_le (R := ℝ) |>.mpr (height_change x v u w (pick x a) hu)
      unfold s d update votes
      push_cast at h'
      split_ifs at * <;> grind
    have hsq : votes x u a ≤ d^2 := by
      by_cases ha : pick x a = u
      · simp only [votes,ha,ne_of_apply_ne x hu.ne,↓reduceIte,mul_zero] at he ⊢
        nlinarith
      · rw [votes,ite_eq_right ha]
        exact sq_nonneg _
    exact sub_le_sub (mul_le_mul_of_nonneg_left he hr) hsq
  have h' := sum_le_sum (s := univ) fun a _ => point a
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum,votes_sum,votes_sum] at h'
  obtain ⟨ha,hb⟩ := low_cost hn x v u w h hu
  change s * rate x v ≤ 2 at hb
  linarith only [h', ha, mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (hb.trans ha))]

theorem tie_loss (hn : 3 ≤ n) (x : State n) (i : Fin n) (hi : x i = x (i+1))
    {r : ℝ} (hr : 0 ≤ r) :
    (∑ a, quadLoss r (barrier (i,false) (update x a) - barrier (i,false) x)) ≤ -2 := by
  have point (a : Mark n) :
      quadLoss r (barrier (i,false) (update x a) - barrier (i,false) x) ≤
        0 - (votes x i a + votes x (i+1) a) := by
    have hne := next_ne hn i
    simp only [quadLoss,barrier,Bool.false_eq_true,↓reduceIte,update,addJob,votes]
    by_cases h : pick x a = i
    · simp [h,hi,hne,hne.symm]; linarith
    by_cases h' : pick x a = i+1
    · simp [h',hi,hne,hne.symm]; linarith
    simp [h,h',Ne.symm h,Ne.symm h',hi]
  have hs := sum_le_sum (s := univ) fun a _ => point a
  rw [sum_sub_distrib,sum_const_zero,sum_add_distrib,votes_sum,votes_sum,rate_eq hn,
    rate_eq hn,add_sub_cancel_right] at hs
  have he : pref (x i) (x (i+1)) = 1 := by simp [pref,hi]
  have he' : pref (x (i+1)) (x i) = 1 := by simp [pref,hi]
  linarith only [hs,he,he',(pref_limits (x i) (x (i-1))).1,
    (pref_limits (x (i+1)) (x (i+1+1))).1]

theorem barrier_loss (hn : 3 ≤ n) (x : State n) (i : Mark n) (h : ¬hit around (pick x) i)
    {r : ℝ} (hr : 0 ≤ r) :
    jobs n (fun a => quadLoss r (barrier i (update x a) - barrier i x)) ≤ -1/(n:ℝ) := by
  have hp := NeZero.pos n
  rw [jobs_sum,div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : ∑ a, quadLoss r (barrier i (update x a) - barrier i x) ≤ -2 := by
    rw [barrier_hit hn] at h
    obtain ⟨i,_|_⟩ := i
    · apply tie_loss hn x i _ hr
      by_contra he
      simp [barrier,he] at h
    · by_cases ha : x i < x (i+1)
      · exact height_loss hn x (i+1) i (i+1+1) (Or.inl ⟨by simp,rfl⟩) ha hr
      have hb : x (i+1+1) < x (i+1) := by
        by_contra he
        apply h
        have h1 : height x (i+1) i (i+1+1) = 0 := by unfold height; omega
        simp [barrier,h1]
      have eq (y : State n) : barrier (i,true) y = (height y (i+1) (i+1+1) i : ℝ) := by
        simp [barrier,height,add_comm]
      simp only [eq]
      exact height_loss hn x (i+1) (i+1+1) i (Or.inr ⟨rfl,by simp⟩) hb hr
  linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg n)]

end
end RingGap
