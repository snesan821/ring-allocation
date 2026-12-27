import EmpiricalBound

namespace RingGap
noncomputable section
open Finset Real Filter
variable {n H : ℕ} [NeZero n] [NeZero H] {K : ℝ}

theorem start_rotate (i : Fin n) (f : State n → ℝ) :
    start H n (fun x => f (turn i x)) = start H n f := by
  rw [start_eq,start_eq]
  simp only [← rotate_chain, show turn i (0 : State n) = 0 from rfl]

theorem edge_sum (K : ℝ) (i : Fin n) :
    start H n (tails K) = (n:ℝ)*start H n (fun x => tail K (slope i x)) := by
  have same (j : Fin n) : start H n (fun x => tail K (slope j x)) =
      start H n (fun x => tail K (slope i x)) := by
    rw [← start_rotate (H := H) (j-i) (fun x => tail K (slope i x))]
    have he : i+1+(j-i) = j+1 := by abel
    simp [slope,load,turn,he]
  unfold tails
  simp only [Avg.sum,same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def edgeCost (K : ℝ) := 10^32 * (2 + 2*log K)

theorem elapsed_threshold (n : ℕ) [NeZero n] (hk : 1 ≤ K) :
    logT n ⌈(n:ℝ)*K^2⌉₊ ≤ 2 + 2*log K := by
  let m := ⌈(n:ℝ)*K^2⌉₊
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have np : 0 < (n:ℝ) := by linarith
  have kp : 0 < K := by linarith
  have hm : max ((m:ℝ)/n) 1 ≤ 2*K^2 := by
    have hs : 1 ≤ K^2 := one_le_pow₀ hk
    apply max_le _ (by linarith)
    rw [div_le_iff₀ np]
    have hu : (m:ℝ) < (n:ℝ)*K^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu,one_le_mul_of_one_le_of_one_le hp hs]
  have hl := log_le_log (by positivity) hm
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at hl
  change logT n m ≤ _
  unfold logT
  linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem edge_tail (hn : 3 ≤ n) (hk : 1 ≤ K) (i : Fin n)
    (h : Long n H ⌈(n:ℝ)*K^2⌉₊) :
    K * start H n (fun x => tail K (slope i x)) ≤ edgeCost K := by
  let m := ⌈(n:ℝ)*K^2⌉₊
  have ht := close hn h 0 (by omega) K hk (Nat.le_ceil _)
  change K * start H n (tails K) ≤ (n:ℝ) * (10^32 * logT n m) at ht
  rw [edge_sum K i,mul_left_comm] at ht
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact (le_of_mul_le_mul_left ht np).trans
    (mul_le_mul_of_nonneg_left (elapsed_threshold n hk) (by norm_num))

/-- Uniform in ring size, with only a logarithm of the threshold. -/
theorem invariant_tail (hn : 3 ≤ n) {μ : Weights (State n)} (s : Invariant μ)
    (hk : 1 ≤ K) (i : Fin n) :
    ∃ a, K*a ≤ edgeCost K ∧ HasSum (fun x => μ.w x * tail K (slope i x)) a := by
  have kp : 0 < K := by linarith
  have ht : ∀ᶠ j in atTop, empirical j (fun x => tail K (slope i x)) 0 ≤ edgeCost K/K := by
    filter_upwards [eventually_long n ⌈(n:ℝ)*K^2⌉₊] with j hj
    exact (le_div_iff₀' kp).mpr (edge_tail hn hk i hj)
  obtain ⟨a,ha,hs⟩ := empirical_unbounded s (fun _ => tail_pos _ _)
    (fun x c => by simp [slope,load,shift]) ht
  exact ⟨a,(le_div_iff₀' kp).mp ha,hs⟩

def large (K : ℝ) (i : Fin n) (x : State n) := if K < |slope i x| then (1:ℝ) else 0

theorem edge_probability (hn : 3 ≤ n) (hk : 1 ≤ K) (i : Fin n)
    (h : Long n H ⌈(n:ℝ)*K^2⌉₊) :
    K^2 * start H n (large K i) ≤ edgeCost K := by
  have ht := (start H n).mono (f := fun x => K * large K i x)
    (g := fun x => tail K (slope i x)) fun x => by
      unfold large tail
      split <;> simp_all only [mul_one,mul_zero] <;> linarith
  rw [Avg.scale] at ht
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht (by linarith)).trans (edge_tail hn hk i h)

end
end RingGap
