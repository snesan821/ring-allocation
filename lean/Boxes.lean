import Second

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def representative (x : State n) := shift x (-x 0)
def atom (y x : State n) : ℝ := if representative x = y then 1 else 0

theorem rep_shift (x : State n) (c : ℤ) : representative (shift x c) = representative x := by
  funext i
  simp only [representative,shift]
  ring

theorem atom_test (y : State n) : Test 1 (atom y) := by
  refine ⟨fun x => by unfold atom; split <;> norm_num,fun x => by unfold atom; split <;> norm_num,?_⟩
  intro x c
  change atom y (shift x c) = _
  rw [atom,rep_shift,atom]

def frequency (k : ℕ) (y : State n) := empirical k (atom y) 0

theorem frequency_sum (k : ℕ) (t : Finset (State n)) {B : ℝ} {f : State n → ℝ}
    (h : Test B f) :
    ∑ y ∈ t, frequency k y * f y =
      start (k+1) n (fun x => if representative x ∈ t then f x else 0) := by
  have he (x : State n) :
      (if representative x ∈ t then f x else 0) = ∑ y ∈ t, atom y x * f y := by
    have hh : f (representative x) = f x := h.shifts x _
    simp [atom,ite_mul,hh]
  simp only [he,Avg.sum,Avg.right]
  rfl

theorem frequency_le (k : ℕ) (t : Finset (State n)) {B : ℝ} {f : State n → ℝ}
    (h : Test B f) :
    ∑ y ∈ t, frequency k y * f y ≤ empirical k f 0 := by
  rw [frequency_sum k t h]
  change _ ≤ start (k+1) n f
  exact Avg.mono _ fun x => by split; exact le_rfl; exact h.pos _

def box (n r : ℕ) := Fintype.piFinset (fun _ : Fin n => Icc (-(r:ℤ)) (r:ℤ))

theorem inside_box {r : ℕ} {x : State n} (h : gap x ≤ r) :
    representative x ∈ box n r := by
  refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
  have h1 := (pair_le_gap x 0 i).trans h
  have h2 := (pair_le_gap x i 0).trans h
  unfold load at h1 h2
  norm_cast at h1 h2
  simp only [representative,shift]
  omega

theorem tight {B : ℝ} {f : State n → ℝ} (h : Test B f) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset (State n), ∀ k, empirical k f 0 ≤ (∑ y ∈ t, frequency k y * f y) + ε := by
  have hb := (h.pos 0).trans (h.bound 0)
  obtain ⟨r,hr⟩ := exists_nat_gt (B * n / ε)
  have hp : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  refine ⟨box n r,?_⟩
  intro k
  have hh (x : State n) :
      f x ≤ (if representative x ∈ box n r then f x else 0) + (B/r)*gap x := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (gap_nonneg x))
    next hv =>
      have hl : (r:ℝ) ≤ gap x := le_of_not_ge (fun hg => hv (inside_box hg))
      rw [zero_add]
      exact (h.bound x).trans (by
        simpa only [div_mul_cancel₀ B hp.ne'] using mul_le_mul_of_nonneg_left hl
          (show 0 ≤ B/r by positivity))
  rw [frequency_sum k _ h]
  have ht := (start (k+1) n).mono hh
  rw [Avg.add,Avg.scale] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hu : start (k+1) n gap ≤ n := by linarith only [start_gap (n := n) (k+1)]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [(div_lt_iff₀ hε).mp hr]

end
end RingGap
