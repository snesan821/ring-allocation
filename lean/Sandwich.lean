import Trace

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def shift (x : State n) (c : ℤ) : State n := fun i => x i + c

theorem update_shift (x : State n) (c : ℤ) (i : Mark n) :
    update (shift x c) i = shift (update x i) c := by
  funext v
  simp only [update,shift,addJob,pick,add_lt_add_iff_right,add_left_inj]
  omega

theorem update_order {x y : State n} (h : x ≤ y) (i : Mark n) :
    update x i ≤ update y i := by
  intro v
  have hv := h v
  have hl := h i.1
  have hr := h (i.1 + 1)
  unfold update addJob
  have hh : v = pick x i → x v = y v → v = pick y i := by
    intro he he'
    simp only [pick] at he ⊢
    split at he <;> rw [he] at he' ⊢ <;> split <;> grind
  split <;> split <;> first | omega | grind

theorem compare {x y : State n} {a b : ℤ} (ha : shift x a ≤ y) (hb : y ≤ shift x b)
    (m : ℕ) : chain m y gap ≤ chain m x gap + ((b : ℝ) - a) := by
  induction m generalizing x y with
  | zero =>
    change gap y ≤ gap x + _
    obtain ⟨i,j,h⟩ := gap_pair y
    have hi : load i y ≤ load i x + (b:ℝ) := by
      unfold load
      exact_mod_cast (show y i ≤ x i + b from hb i)
    have hj : load j x + (a:ℝ) ≤ load j y := by
      unfold load
      exact_mod_cast (show x j + a ≤ y j from ha j)
    linarith only [hi,hj,h,pair_le_gap x i j]
  | succ m ih =>
    rw [chain_succ,chain_succ,← (jobs n).const ((b:ℝ)-a),← Avg.add]
    exact Avg.mono _ fun i => ih (by rw [← update_shift]; exact update_order ha i)
      (by rw [← update_shift]; exact update_order hb i)

theorem sandwich (x : State n) (k : ℕ) :
    P^[k] gap (0 : State n) ≤ chain k x gap + gap x := by
  let lo := univ.inf' univ_nonempty x
  let hi := univ.sup' univ_nonempty x
  have ha : shift x (-hi) ≤ 0 := fun i => by
    change x i + -hi ≤ 0
    have : x i ≤ hi := le_sup' x (mem_univ i)
    omega
  have hb : 0 ≤ shift x (-lo) := fun i => by
    change 0 ≤ x i + -lo
    have : lo ≤ x i := inf'_le x (mem_univ i)
    omega
  rw [← chain_eq]
  have h := compare ha hb k
  push_cast at h
  change _ ≤ _ + ((hi:ℝ) - lo)
  linarith only [h]

theorem sand_avg (E : Avg (State n)) (k : ℕ) :
    P^[k] gap (0 : State n) ≤ E (fun x => chain k x gap) + E gap := by
  rw [← Avg.add]
  exact E.ge fun x => sandwich x k

end
end RingGap
