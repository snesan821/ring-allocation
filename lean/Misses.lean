import Midpoint

namespace RingGap
noncomputable section
open Finset Real
variable {n : ℕ} [NeZero n]

def TailBound (E : Avg (State n)) (M : ℕ) (A : ℝ) : Prop :=
  ∀ j ≤ M, ∀ K : ℝ, 1 ≤ K → n*K^2 ≤ M → K * after E j (tails K) ≤ n*A

theorem misses_unit (m : ℕ) (x : State n) : misses m x ≤ 2*n := by
  simpa [misses,mul_comm] using sum_le_sum (s := univ) fun i _ => (survive_unit i m x).2

theorem misses_pos (m : ℕ) (x : State n) : 0 ≤ misses m x :=
  sum_nonneg fun i _ => (survive_unit i m x).1

private theorem miss_combine {N A a m K p q t : ℝ} (ha : 0 ≤ a)
    (hm : m ≤ 3*a) (h0 : 0 ≤ m) (hn : 0 < N) (hp : 0 ≤ p)
    (hk : 0 < K) (hs : m ≤ 32768*N*K^2) (ht : 0 ≤ t)
    (tail' : K*t ≤ N*A) (prev : a*p ≤ 262144*N^2*A)
    (rec : K*q ≤ K/8*p + 4*t) : m*q ≤ 262144*N^2*A := by
  have h1 := mul_le_mul_of_nonneg_left rec h0
  have h2 := mul_le_mul_of_nonneg_right hs ht
  have h3 := mul_le_mul_of_nonneg_left tail' (mul_pos hn hk).le
  have h4 := mul_le_mul_of_nonneg_right hm (mul_nonneg hk.le hp)
  have h5 := mul_le_mul_of_nonneg_left prev hk.le
  apply le_of_mul_le_mul_left _ hk
  linarith only [h1,h2,h3,h4,h5,show 0 ≤ a*K*p by positivity]

theorem miss_length (hn : 3 ≤ n) {E : Avg (State n)} {M : ℕ} {A : ℝ}
    (ha : 1 ≤ A) (tail' : TailBound E M A) (j : ℕ) (m : ℕ) (hjm : j + m ≤ M) :
    (m:ℝ) * after E j (misses m) ≤ 262144 * (n:ℝ)^2 * A := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 32768*n
    · have h1 : (m:ℝ) ≤ 32768*n := by exact_mod_cast small.le
      have h2 := (after E j).le (misses_unit m)
      linarith only [mul_le_mul_of_nonneg_right h1 np.le,
        mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)),
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m),sq_nonneg (n:ℝ)]
    let a := m/2
    let b := m-a
    have he : m = a+b := by unfold a b; omega
    have h1 : (m:ℝ) ≤ 3*a := by exact_mod_cast (show m ≤ 3*a by unfold a; omega)
    have h2 : (m:ℝ) ≤ 2*b := by exact_mod_cast (show m ≤ 2*b by unfold b a; omega)
    have h3 : 128^2*(n:ℝ) ≤ b := by exact_mod_cast (show 128^2*n ≤ b by unfold b a; omega)
    let K := sqrt (b/n)/128
    have hk : 1 ≤ K := by
      rw [show K = _ from rfl,le_div_iff₀ (by norm_num : (0:ℝ)<128),one_mul]
      exact (le_sqrt (by norm_num) (by positivity)).mpr ((le_div_iff₀ np).mpr h3)
    have hb : (b:ℝ) = n*(128*K)^2 := by
      unfold K
      rw [mul_div_cancel₀ _ (by norm_num), sq_sqrt (by positivity),mul_div_cancel₀ _ np.ne']
    have hs : n*K^2 ≤ (M:ℝ) := by
      have h4 : (b:ℝ) ≤ M := by exact_mod_cast (show b ≤ M by omega)
      linarith only [hb,h4,mul_nonneg np.le (sq_nonneg K)]
    have hr := split_total hn (after E j) hk a b hb
    rw [← he,after_compose] at hr
    apply miss_combine (Nat.cast_nonneg a) h1 (Nat.cast_nonneg m) np
      ((after E j).ge (misses_pos a)) (show 0 < K by linarith)
      (by linarith only [hb,h2]) _ (tail' (j+a) (by omega) K hk hs)
      (ih a (by unfold a; omega) (by omega)) hr
    exact Avg.ge _ fun _ => sum_nonneg fun _ _ => tail_pos _ _

end
end RingGap
