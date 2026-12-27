import SquareMemory

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem compare_square {x y : State n} {a b : ℤ} (ha : shift x a ≤ y) (hb : y ≤ shift x b)
    (m : ℕ) : chain m y gap2 ≤ 2 * chain m x gap2 + 2*((b : ℝ) - a)^2 := by
  induction m generalizing x y with
  | zero =>
    change gap y ^ 2 ≤ 2 * gap x ^ 2 + _
    have h : gap y ≤ gap x + ((b:ℝ)-a) := compare ha hb 0
    linarith only [pow_le_pow_left₀ (gap_nonneg _) h 2,sq_nonneg (gap x - ((b:ℝ)-a))]
  | succ m ih =>
    rw [chain_succ,chain_succ,← Avg.scale,← (jobs n).const (2*((b : ℝ) - a)^2),← Avg.add]
    exact Avg.mono _ fun i => ih (by rw [← update_shift]; exact update_order ha i)
      (by rw [← update_shift]; exact update_order hb i)

theorem square_sandwich (x : State n) (k : ℕ) :
    chain k (0 : State n) gap2 ≤ 2*chain k x gap2 + 2*gap2 x := by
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
  have h := compare_square ha hb k
  push_cast at h
  change _ ≤ _ + 2*((hi:ℝ)-lo)^2
  linarith only [h]

theorem double_window {H k : ℕ} [NeZero H] (hk : k+k ≤ H) (g : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ g j) {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i, c ≤ 2*g (i+k) + 2*g i) :
    c ≤ 8 * ((∑ i ∈ range H, g i) / H) := by
  have h1 := sum_le_sum (s := range (H-k)) fun i _ => hs i
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h1
  have h2 := sum_range_add g k (H-k)
  rw [show k+(H-k) = H by omega] at h2
  simp_rw [Nat.add_comm k] at h2
  have h3 : ∑ i ∈ range (H-k), g i ≤ ∑ i ∈ range H, g i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => hp i
  have h4 : 0 ≤ ∑ i ∈ range k, g i := sum_nonneg fun i _ => hp i
  have h5 : (H:ℝ) ≤ 2*((H-k:ℕ):ℝ) := by exact_mod_cast (show H ≤ 2*(H-k) by omega)
  have nh := NeZero.pos H
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_right h5 hc]

theorem start_square {H k : ℕ} [NeZero H] (hk : k+k ≤ H) (m : ℕ) :
    P^[k] gap2 (0 : State n) ≤ 8 * after (start H n) m gap2 := by
  let g (i : ℕ) := chain (i+m) (0 : State n) gap2
  rw [← chain_eq,after_eq,start_eq]
  simp_rw [← compose]
  refine double_window hk g (fun _ => Avg.ge _ fun _ => sq_nonneg _)
    (Avg.ge _ fun _ => sq_nonneg _) ?_
  intro i
  unfold g
  rw [show i+k+m = i+m+k by omega,compose (i+m) k,← Avg.scale,← Avg.scale,← Avg.add]
  exact Avg.ge _ fun x => square_sandwich x k

end
end RingGap
