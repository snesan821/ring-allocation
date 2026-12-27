import Compare

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def excesses (K : ℝ) (x : State n) := ∑ i, excess K i x

theorem plus_pair (g K : ℝ) (hk : 0 ≤ K) :
    tail (2*K) g ≤ 2*(plus K (-g)+plus K g) ∧ plus K (-g)+plus K g ≤ |g| := by
  unfold tail plus
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem pair_excess {K : ℝ} (hk : 0 ≤ K) (x : State n) :
    tails (2*K) x ≤ 2*excesses K x ∧ excesses K x ≤ variation x := by
  unfold excesses excess variation tails
  rw [tilt_sum (plus K),mul_sum]
  exact ⟨sum_le_sum fun _ _ => (plus_pair _ K hk).1,sum_le_sum fun _ _ => (plus_pair _ K hk).2⟩

theorem tails_le (K : ℝ) (x : State n) : tails K x ≤ variation x := by
  refine sum_le_sum fun i _ => ?_
  rw [tail]
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem tails_pos (K : ℝ) (x : State n) : 0 ≤ tails K x :=
  sum_nonneg fun _ _ => tail_pos _ _

theorem variation_shift (H : ℕ) [NeZero H] {f : State n → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ variation x) (j : ℕ) :
    |after (start H n) j f - start H n f| ≤ (j:ℝ)*(2*n^2)/H := by
  apply start_shift _ h0
  intro i
  have h (x : State n) : variation x ≤ (n:ℝ)*gap x := by
    have hh (v : Fin n) : |slope v x| ≤ gap x := by
      rw [slope,abs_le]
      constructor <;> linarith only [pair_le_gap x v (v+1),pair_le_gap x (v+1) v]
    simpa [variation] using sum_le_sum (s := univ) fun v _ => hh v
  have ht := (chain i (0 : State n)).mono fun x => (h1 x).trans (h x)
  rw [Avg.scale,chain_eq i 0 gap] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (linear (n := n) i) (Nat.cast_nonneg n),
    Nat.cast_nonneg (α := ℝ) n]

theorem excess_shift (H : ℕ) [NeZero H] {K : ℝ} (hk : 0 ≤ K) (j : ℕ) :
    start H n (excesses K) - later (start H n) j (excesses K) ≤ (j:ℝ)*(2*n^2)/H := by
  apply sub_le_comm.mp
  refine later_ge _ fun a ha => ?_
  have ht := (abs_le.mp (variation_shift H
    (f := excesses K) (n := n) (fun _ => sum_nonneg fun _ _ => plus_pos _ _)
    (fun x => (pair_excess hk x).2) a)).1
  have hs : (a:ℝ)*(2*n^2)/H ≤ (j:ℝ)*(2*n^2)/H :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha)
      (by positivity)) (by positivity)
  linarith only [ht,hs]

theorem charge_sum (E : Avg (State n)) (K : ℝ) :
    ∑ i, E (chargeTail K i) = 2*E (tails (K/2)) := by
  rw [← Avg.sum,← Avg.scale]
  apply E.eq
  intro x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,chargeTail,sum_add_distrib,tails,two_mul]

theorem later_charge {E : Avg (State n)} {M : ℕ} {K A : ℝ}
    (h : TailBound E M A) (hk : 2 ≤ K) (hK : n*K^2 ≤ (M:ℝ)) (j : ℕ) (hj : j ≤ M) :
    ∑ i, later E j (chargeTail K i) ≤ 4*n*A/K := by
  rw [charge_sum]
  have hk' : 0 < K := by linarith
  suffices later E j (tails (K/2)) ≤ 2*n*A/K by linarith only [this,show 4*(n:ℝ)*A/K = 2*(2*n*A/K) by ring]
  refine later_le _ fun l hl => ?_
  rw [le_div_iff₀ hk']
  have h' : n*(K/2)^2 ≤ (M:ℝ) := by
    linarith only [hK,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg K)]
  linarith only [h l (by omega) (K/2) (by linarith) h']

end
end RingGap
