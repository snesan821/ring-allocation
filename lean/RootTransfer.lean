import Target
import Equilibrium
import Second

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

def StationarySquare : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ μ : Weights (State n), Normalized μ → Invariant μ →
      ∃ a ≤ C * n, HasSum (fun x => μ.w x * gap2 x) a

def RootSquare : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    let U := C * n
    (∀ k : ℕ, P^[k] gap2 (0 : State n) ≤ U) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ a ≤ U, HasSum (fun k => poisson (n*t) k * P^[k] gap2 (0 : State n)) a) ∧
    (∀ μ : Weights (State n), Invariant μ ∨ ClockInvariant μ →
      ∃ a ≤ U, HasSum (fun x => μ.w x * gap2 x) a)

theorem reachable_gap {f g : State n → ℝ} (x : State n) (k : ℕ)
    (h : ∀ y, gap y ≤ gap x + k → f y ≤ g y) : chain k x f ≤ chain k x g := by
  induction k generalizing x with
  | zero => exact h x (by simp)
  | succ k ih =>
    rw [chain_succ,chain_succ]
    apply Avg.mono
    intro a
    refine ih _ fun y hy => h y ?_
    obtain ⟨i,j,he⟩ := gap_pair (update x a)
    simp only [update,load_job] at he hy
    rw [Nat.cast_succ]
    split_ifs at he <;> linarith only [he,hy,pair_le_gap x i j]

theorem capped_square (x : State n) (k : ℕ) :
    let f := fun y : State n => min (gap2 y) ((2*(k:ℝ))^2)
    P^[k] gap2 (0 : State n) ≤ 2*(P^[k] f x + f x) := by
  intro f
  rw [← chain_eq,← chain_eq]
  rcases le_total (gap x) (k:ℝ) with h|h
  · have hf (y : State n) (hy : gap y ≤ gap x + k) : gap2 y ≤ f y :=
      le_min le_rfl (pow_le_pow_left₀ (gap_nonneg _) (by linarith) 2)
    linarith only [square_sandwich x k,reachable_gap x k hf,hf x (by simp)]
  · have hg : gap (0 : State n) ≤ 0 := by
      obtain ⟨i,j,he⟩ := gap_pair (0 : State n)
      simp [he,load]
    have ht : chain k (0 : State n) gap2 ≤ (k:ℝ)^2 := by
      rw [← (chain k (0 : State n)).const ((k:ℝ)^2)]
      exact reachable_gap _ _ fun y hy => pow_le_pow_left₀ (gap_nonneg _) (by linarith) 2
    have hl : (k:ℝ)^2 ≤ f x := le_min (pow_le_pow_left₀ (by positivity) h 2)
      (by nlinarith [sq_nonneg (k:ℝ)])
    have hp : 0 ≤ chain k x f := Avg.ge _ fun _ => le_min (sq_nonneg _) (sq_nonneg _)
    linarith only [ht,hl,hp,sq_nonneg (k:ℝ)]

theorem stationary_to_flat {μ : Weights (State n)} (h : Invariant μ)
    {a : ℝ} (hs : HasSum (fun x => μ.w x * gap2 x) a) (k : ℕ) :
    P^[k] gap2 (0 : State n) ≤ 4*a := by
  let f := fun y : State n => min (gap2 y) ((2*(k:ℝ))^2)
  have ft : Test ((2*(k:ℝ))^2) f := by
    refine ⟨fun _ => le_min (sq_nonneg _) (sq_nonneg _),fun _ => min_le_right _ _,?_⟩
    intro x c
    change min (gap (shift x c)^2) _ = _
    rw [gap_shift]; rfl
  have ht := μ.sums ft.pos ft.bound
  have hk := μ.sums (ft.iter k).pos (ft.iter k).bound
  have h1 := ht.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left
    (show f x ≤ gap2 x from min_le_left _ _) (μ.pos x)) hs.summable
  rw [hs.tsum_eq] at h1
  have h2 := μ.total.mul_right (P^[k] gap2 (0 : State n))
  have h3 := h2.summable.tsum_le_tsum (fun x =>
    show μ.w x * P^[k] gap2 (0 : State n) ≤
      (2:ℝ)*(μ.w x * P^[k] f x + μ.w x * f x) by
        linarith only [mul_le_mul_of_nonneg_left (capped_square x k) (μ.pos x)])
    ((hk.add ht).mul_left 2)
  rw [h2.tsum_eq,tsum_mul_left,hk.tsum_add ht] at h3
  have he := h.iter ft k
  unfold Weights.mean at he
  linarith only [h1,h3,he]

theorem rootSquare_of_stationary (h : StationarySquare) : RootSquare := by
  obtain ⟨C,hC,hu⟩ := h
  refine ⟨4*C,by positivity,?_⟩
  intro n _ hn
  obtain ⟨μ,hm,hi⟩ := exists_equilibrium n
  obtain ⟨a,ha,hs⟩ := hu n hn μ hm hi
  have hk (k : ℕ) : P^[k] gap2 (0 : State n) ≤ 4*C*n := by
    linarith only [stationary_to_flat hi hs k,ha]
  refine ⟨hk,?_,?_⟩
  · intro t ht
    refine poisson_bound _ (by positivity) (fun k => ?_) hk
    rw [← chain_eq]
    exact Avg.ge _ fun _ => sq_nonneg _
  · intro ν hν
    exact stationary_bound (hν.elim id clock_iff.mp) gap2 (fun _ => sq_nonneg _)
      (fun x c => by rw [gap2,gap2,gap_shift]) hk

theorem root_of_square (h : RootSquare) : Root := by
  obtain ⟨C,hC,hu⟩ := h
  refine ⟨sqrt C,by positivity,?_⟩
  intro n _ hn
  have hk (k : ℕ) : P^[k] gap (0 : State n) ≤ sqrt C * sqrt n := by
    have hb := (hu n hn).1 k
    rw [← chain_eq] at hb ⊢
    rw [← sqrt_mul hC.le]
    exact le_sqrt_of_sq_le (((chain k (0 : State n)).sq gap).trans hb)
  refine ⟨hk,?_,?_⟩
  · intro t ht
    refine poisson_bound _ (by positivity) (fun k => ?_) hk
    rw [← chain_eq]
    exact Avg.ge _ gap_nonneg
  · intro μ hμ
    exact stationary_bound (hμ.elim id clock_iff.mp) gap gap_nonneg gap_shift hk

end
end RingGap
