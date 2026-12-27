import Close

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ}

def rankAt (w : State n) (h : ℤ) : ℤ :=
  ∑ i, if w i ≤ h then 1 else -1

def spreadJ (w : State n) : ℤ := ∑ i, ∑ j, |w i - w j|

def transfer (w : State n) (a b : Fin n) : State n :=
  fun v => addJob w a v - if v = b then 1 else 0

theorem rank_raise (w : State n) (a : Fin n) (h : ℤ) :
    rankAt (addJob w a) h = rankAt w h - if w a = h then 2 else 0 := by
  rw [← sum_ite_eq' (s := univ) a (fun _ => if w a = h then (2 : ℤ) else 0) |>.trans
    (ite_eq_left_iff.mpr (by simp))]
  unfold rankAt
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : i = a
  · subst i
    simp only [addJob,↓reduceIte]
    split_ifs <;> omega
  · simp [addJob,e]

theorem spread_raise (w : State n) (a : Fin n) :
    spreadJ (addJob w a) = spreadJ w + 2 * (rankAt w (w a) - 1) := by
  let d (i j : Fin n) : ℤ :=
    if i = a then (if w j ≤ w a then 1 else -1) - (if j = a then 1 else 0) else 0
  have he (i j : Fin n) :
      |addJob w a i - addJob w a j| = |w i - w j| + d i j + d j i := by
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [d,addJob,hi,hj,abs_eq_max_neg] <;> split_ifs <;> omega
  have hs : ∑ i, ∑ j, d i j = rankAt w (w a) - 1 := by
    rw [sum_comm]
    simp [d,sum_sub_distrib,rankAt]
  unfold spreadJ
  simp only [he,sum_add_distrib]
  rw [hs,sum_comm (f := fun i j => d j i),hs]
  ring

theorem spread_transfer (w : State n) (a b : Fin n) (h : a ≠ b) :
    spreadJ (transfer w a b) = spreadJ w +
      2 * (rankAt w (w a) - rankAt w (w b - 1) - 2 +
        (if w a = w b - 1 then 2 else 0)) := by
  have he : addJob (transfer w a b) b = addJob w a := by
    ext v
    exact sub_add_cancel _ _
  have hb : transfer w a b b = w b - 1 := by simp [transfer,addJob,h.symm]
  have hh := spread_raise (transfer w a b) b
  rw [he,spread_raise,hb] at hh
  have hr := rank_raise (transfer w a b) b (w b - 1)
  rw [he,hb,rank_raise,ite_eq_left rfl] at hr
  omega

theorem spread_fall (w : State n) (a b : Fin n) (h : w a < w b) :
    spreadJ (transfer w a b) ≤ spreadJ w - if w a + 2 ≤ w b then 4 else 0 := by
  rw [spread_transfer w a b (by intro e; subst a; omega)]
  have hr : rankAt w (w a) ≤ rankAt w (w b - 1) := by
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  split_ifs <;> omega

end
end RingGap
