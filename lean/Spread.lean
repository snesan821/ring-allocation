import Window

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def flat (n : ℕ) : ℝ := 1/(2*n : ℝ)

@[simp] theorem card_mark (n : ℕ) : Fintype.card (Mark n) = 2*n := by
  simp [Mark, Nat.mul_comm]

omit [NeZero n] in
theorem Law.entry {f : Row n} (hf : Law f) (i : Mark n) : f i ≤ 1 := by
  rw [← hf.mass]
  exact single_le_sum (fun j _ => hf.pos j) (mem_univ i)

theorem Law.energy_eq {f : Row n} (hf : Law f) :
    energy (flat n) f = (∑ i, f i * f i) - flat n := by
  have hp := NeZero.pos n
  have hn : (2 * n : ℝ) * flat n = 1 := mul_one_div_cancel (by positivity)
  calc
    _ = ∑ i, (f i * f i - 2 * flat n * f i + flat n * flat n) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf.mass, sum_const,
        nsmul_eq_mul,card_univ,card_mark, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, hn]
      ring

theorem Law.energy_le {f : Row n} (hf : Law f) : energy (flat n) f ≤ 1 := by
  rw [hf.energy_eq]
  have hs := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hf.entry i) (hf.pos i))
  simp only [mul_one,hf.mass] at hs
  exact (sub_le_self _ (by unfold flat; positivity)).trans hs

theorem reindex (R : ℕ) (f : Row n) :
    ∑ i, f i * ∑ k ∈ range R, diff around f ((around ^ k) i) =
    ∑ i, localMass R f i * diff around f i := by
  simp only [localMass, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (around ^ k) (fun i => f ((around ^ k).symm i) * diff around f i)]
  simp

theorem spread (hn : 3 ≤ n) {R : ℕ} (hp : 0 < R) (hr : R ≤ 2*n)
    (f : Row n) (hf : Law f) :
    energy (flat n) f - (1 / (R:ℝ) - flat n) ≤ ∑ i, localMass R f i * diff around f i := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (window hn hp hr f hf i) (hf.pos i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hf.mass, one_mul] at h
  rw [hf.energy_eq, ← reindex]
  linarith only [h]

theorem energy_tv (hn : 3 ≤ n) (f : Row n) (hf : Law f) :
    energy (flat n) f ≤ tv around f := by
  have h := spread hn (R := 2*n) (by omega) le_rfl f hf
  simp only [Nat.cast_mul,Nat.cast_ofNat,flat,sub_self,sub_zero] at h
  refine h.trans (sum_le_sum fun i _ => ?_)
  simpa using mul_le_mul_of_nonneg_right (local_unit hn le_rfl f hf i).2
    (show 0 ≤ diff around f i from abs_nonneg _)

def delta (i : Mark n) : Row n := fun j => if i = j then 1 else 0

omit [NeZero n] in
theorem law_delta (i : Mark n) : Law (delta i) :=
  ⟨fun j => by unfold delta; split <;> norm_num, by simp [delta]⟩

theorem transpose (xs : List (State n)) (i j : Mark n) :
    pass xs (delta i) j = pass xs.reverse (delta j) i := by
  simpa [delta, mul_ite, ite_mul] using pass_dual xs (delta i) (delta j)

end
end RingGap
