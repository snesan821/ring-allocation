import LocalCharge

namespace RingGap.Arc
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem bank_nonnegative (L : ℝ) (f w : Row n) : 0 ≤ bank L f w := by
  have h : ∑ i, diff around f i ^ 2 ≤ 4 * energy (flat n) f := by
    calc
      _ ≤ ∑ i, (2 * (f (around i)-flat n)^2 + 2 * (f i-flat n)^2) := by
        refine sum_le_sum fun i _ => ?_
        rw [diff,sq_abs]
        linarith [sq_nonneg (f (around i) + f i - 2*flat n)]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp around (fun i => (f i-flat n)^2)]
        unfold energy
        ring
  have ht : 0 ≤ tv around f := sum_nonneg fun _ _ => abs_nonneg _
  have hp := sum_le_sum (s := univ) fun i _ => pay L (w i) (diff around f i)
  rw [← mul_sum] at hp
  unfold bank
  linarith only [hp, mul_le_mul_of_nonneg_left h (show 0 ≤ L^2/256 by positivity),
    mul_nonneg (sq_nonneg L) ht]

def pathCost (L : ℝ) (Z : ℕ → Row n) : List (State n) → Row n → Row n → ℝ
  | [], _, _ => 0
  | x :: xs, f, a => bill L f a (Z xs.length) + pathCost L Z xs (proj (pick x) f) (age x a)

theorem along (hn : 3 ≤ n) {L : ℝ} (hl : 0 ≤ L)
    {Z : ℕ → Row n} (hz : ∀ j i, 0 ≤ Z j i ∧ Z j i ≤ 1)
    (xs : List (State n)) {f a w : Row n} (hf : Law f) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ L) :
    pathCost L Z xs f a ≤ bank L f w := by
  induction xs generalizing f a w with
  | nil => exact bank_nonnegative L f w
  | cons x xs ih =>
    let z := Z xs.length
    have h (i : Mark n) : 0 ≤ advance x L a w z i ∧ advance x L a w z i ≤ age x a i ∧
        advance x L a w z i ≤ L := by
      obtain ⟨h1,h2,h3⟩ := hw i
      have h4 := hz xs.length i
      simp only [advance,age,older,z]
      split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith [ha i]
    rw [pathCost]
    exact (add_le_add le_rfl (ih (hf.step x) (age_nonneg ha x) h)).trans
      (one hn x hl hf ha hw (hz xs.length))

theorem product (hn : 3 ≤ n) {L : ℝ} (hl : 0 ≤ L)
    {Z : ℕ → Row n} (hz : ∀ j i, 0 ≤ Z j i ∧ Z j i ≤ 1)
    (xs : List (State n)) {f : Row n} (hf : Law f) :
    pathCost L Z xs f 0 ≤ L^2*tv around f + L^2/64*energy (flat n) f := by
  have h := along hn hl hz xs hf (a := 0) (w := 0) (fun _ => le_rfl)
    (fun _ => ⟨le_rfl,le_rfl,hl⟩)
  simpa [bank,pot] using h

end
end RingGap.Arc
