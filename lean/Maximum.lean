import Martingale

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

def peak (m : ℕ) (x y : State n) :=
  univ.sup' univ_nonempty (fun v => |dev m x v y|)

theorem both (hn : 3 ≤ n) (m : ℕ) (x : State n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    history m x (fun t => exp (r * peak m x t.2 - r^2 * billPath budget m t.1)) ≤ 2*n := by
  let G := fun v t => expo r m x v t + expo (-r) m x v t
  have point (t : History n) :
      exp (r * peak m x t.2 - r^2 * billPath budget m t.1) ≤ ∑ v, G v t := by
    obtain ⟨v,hv,he⟩ := exists_mem_eq_sup' univ_nonempty (fun v => |dev m x v t.2|)
    refine le_trans ?_ (single_le_sum (f := fun i => G i t)
      (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) hv)
    unfold peak G expo
    rw [he,neg_sq]
    rcases le_total 0 (dev m x v t.2) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  apply le_trans (Avg.mono _ point)
  rw [Avg.sum]
  have h (v) : history m x (G v) ≤ 2 := by
    unfold G
    rw [Avg.add]
    have h' : |r| ≤ 1 := by rwa [abs_of_pos hr]
    linarith only [exponential hn m x v h',exponential hn m x v (r := -r) (by rwa [abs_neg])]
  simpa [nsmul_eq_mul,mul_comm] using sum_le_sum (s := univ) (fun v _ => h v)

theorem max_fluctuation (hn : 3 ≤ n) (m : ℕ) (x : State n) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) :
    r * chain m x (peak m x) ≤ log (2*n) + r^2 * cost budget m x := by
  have h := le_trans ((history m x).exp _) (both hn m x hr hr')
  rw [Avg.sub,Avg.scale,Avg.scale,hist_end] at h
  have hp := NeZero.pos n
  exact sub_le_iff_le_add.mp ((le_log_iff_exp_le (by positivity)).mpr h)

def meanRange (m : ℕ) (x : State n) :=
  univ.sup' univ_nonempty fun i =>
    univ.sup' univ_nonempty fun j => chain m x (load i) - chain m x (load j)

theorem pair_le_gap (y : State n) (i j : Fin n) :
    load i y - load j y ≤ gap y := by
  unfold load gap
  exact sub_le_sub (Int.cast_le.mpr (le_sup' y (mem_univ i)))
    (Int.cast_le.mpr (inf'_le y (mem_univ j)))

theorem gap_pair (y : State n) : ∃ i j, gap y = load i y - load j y := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty y
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty y
  exact ⟨i,j,by rw [gap, hi,hj]; rfl⟩

theorem event_bound (hn : 3 ≤ n) (m : ℕ) (x : State n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r * chain m x gap ≤ r * meanRange m x + 2 * (log (2*n) + r^2 * cost budget m x) := by
  have h : chain m x gap ≤ chain m x (fun y => meanRange m x + 2 * peak m x y) := by
    apply Avg.mono
    intro y
    obtain ⟨i,j,e⟩ := gap_pair y
    have hm : chain m x (load i) - chain m x (load j) ≤ meanRange m x :=
      (le_sup' (fun j => chain m x (load i) - chain m x (load j)) (mem_univ j)).trans
      (le_sup' (fun i => univ.sup' univ_nonempty (fun j =>
        chain m x (load i) - chain m x (load j))) (mem_univ i))
    have hp (v) : |dev m x v y| ≤ peak m x y := le_sup' (fun v => |dev m x v y|) (mem_univ v)
    have a := (abs_le.mp (hp i)).2
    have b := (abs_le.mp (hp j)).1
    unfold dev at a b
    linarith only [e,hm,a,b]
  rw [Avg.add,Avg.const,Avg.scale] at h
  linarith only [max_fluctuation hn m x hr hr',mul_le_mul_of_nonneg_left h hr.le]

end
end RingGap
