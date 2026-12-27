import LocalToll
import LiftContrast

namespace RingGap.Sharp
noncomputable section
open Finset Lift
variable {n R : ℕ} [NeZero n]

theorem sliding_weight (hn : 3 ≤ n) (hr : R ≤ 2*n) (f : Row n) (hf : Law f) :
    Weight R (localMass R f) := by
  refine ⟨local_unit hn hr f hf,?_⟩
  unfold localMass
  rw [sum_comm]
  simp only [Equiv.sum_comp,hf.mass,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact le_rfl

def peak (xs : List (State n)) :=
  univ.sup' univ_nonempty fun j => ∑ i, col xs j i ^ 2

def scan (R : ℕ) (xs : List (State n)) (j : Mark n) :=
  ∑ i, assess (localMass R (delta j)) (pass xs (delta i))

def osc (R : ℕ) (xs : List (State n)) :=
  min 2 (univ.sup' univ_nonempty (scan R xs))

def modulus (R : ℕ) (xs : List (State n)) :=
  min (4*peak xs) (worst xs * osc R xs)

theorem column_peak (xs : List (State n)) (j : Mark n) :
    ∑ i, col xs j i ^ 2 ≤ peak xs :=
  le_sup' (fun a => ∑ i, col xs a i ^ 2) (mem_univ j)

theorem peak_pos (xs : List (State n)) : 0 ≤ peak xs :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (column_peak xs (0,false))

theorem peak_coarse (hn : 3 ≤ n) (xs : List (State n)) : peak xs ≤ worst xs.reverse :=
  sup'_le _ _ fun i _ => column_bound hn xs i

theorem peak_energy (xs : List (State n)) {P : ℝ}
    (h : ∀ i, energy (flat n) (pass xs.reverse (delta i)) ≤ P) : peak xs ≤ P := by
  apply sup'_le
  intro i _
  simp only [col,transpose xs]
  exact h i

theorem peak_unit (xs : List (State n)) : peak xs ≤ 1 :=
  peak_energy xs fun i => ((law_delta i).pass _).energy_le

theorem osc_pos (R : ℕ) (xs : List (State n)) : 0 ≤ osc R xs := by
  refine le_min (by norm_num) (le_trans ?_ (le_sup' (scan R xs) (mem_univ (0,false))))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (sum_nonneg fun _ _ => (law_delta _).pos _) (abs_nonneg _)

theorem modulus_pos (R : ℕ) (xs : List (State n)) : 0 ≤ modulus R xs :=
  le_min (mul_nonneg (by norm_num) (peak_pos _)) (mul_nonneg (worst_nonneg _) (osc_pos _ _))

theorem scan_reindex (R : ℕ) (w f : Row n) :
    ∑ i, w i * ∑ k ∈ range R, diff around f ((around ^ k) i) =
    ∑ i, localMass R w i * diff around f i := by
  simp only [localMass, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (around ^ k) (fun i => w ((around ^ k).symm i) * diff around f i)]
  simp

theorem walk_abs (f : Row n) (i : Mark n) {k : ℕ} (hk : k ≤ R) :
    |f ((around ^ k) i) - f i| ≤ assess (localMass R (delta i)) f := by
  have hw := scan_reindex R (delta i) f
  simp only [delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte] at hw
  unfold assess
  rw [← hw]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun _ _ _ => abs_nonneg _))
  clear hk hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ',Equiv.Perm.mul_apply,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl ih)

theorem osc_bound (xs : List (State n)) {a j : Mark n}
    (h : ∃ k ≤ R, (around ^ k) a = j) :
    ∑ i, |col xs j i - col xs a i| ≤ osc R xs := by
  obtain ⟨k,hk,rfl⟩ := h
  simp only [col,sub_sub_sub_cancel_right]
  refine le_min ?_ ((sum_le_sum fun i _ => walk_abs (pass xs (delta i)) a hk).trans
    (le_sup' (scan R xs) (mem_univ a)))
  have hu := columns xs delta (by simp [delta])
  have he (i : Mark n) :
      |pass xs (delta i) ((around ^ k) a) - pass xs (delta i) a| ≤
      pass xs (delta i) ((around ^ k) a) + pass xs (delta i) a := abs_sub_le_iff.mpr
    (by constructor <;> linarith only [((law_delta i).pass xs).pos ((around ^ k) a),
      ((law_delta i).pass xs).pos a])
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,hu,hu]; norm_num

theorem column_modulus (hn : 3 ≤ n) (hr : R ≤ 2*n) (xs : List (State n))
    {a j : Mark n} (h : ∃ k ≤ R, (around ^ k) a = j) :
    ∑ i, (col xs j i - col xs a i)^2 ≤ modulus R xs := by
  apply le_min
  · have he := sum_le_sum (s := univ) fun i _ =>
      (show (col xs j i-col xs a i)^2 ≤ 2*col xs j i^2+2*col xs a i^2 by
        linarith only [sq_nonneg (col xs j i + col xs a i)])
    rw [sum_add_distrib,← mul_sum,← mul_sum] at he
    linarith only [he,column_peak xs j,column_peak xs a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (osc_bound xs h) (worst_nonneg xs))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sq_abs,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨k,hk,rfl⟩ := h
  rw [col,col,sub_sub_sub_cancel_right]
  refine (walk_abs _ a hk).trans (le_trans ?_
    (le_sup' (fun i => tv around (pass xs (delta i))) (mem_univ i)))
  exact sum_le_sum fun v _ => mul_le_of_le_one_left (abs_nonneg _)
    (local_unit hn hr _ (law_delta a) v).2

end
end RingGap.Sharp
