import SmoothStep

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

variable {p : ℕ}

def terminal (m : ℕ) (x : State n) (z : Vec n) (y : State n) : Vec n :=
  fun i => z i + dev m x i y

theorem smooth_walk (hn : 3 ≤ n) (hp : 0 < p) (hc : (n:ℝ) ≤ 3^p)
    (m : ℕ) (x : State n) (z : Vec n) :
    chain m x (fun y => smooth p (terminal m x z y)) ≤
      smooth p z + (54*p)*cost budget m x := by
  induction m generalizing x z with
  | zero =>
    have ht : terminal 0 x z x = z := by
      ext i
      change z i + (load i x - load i x) = z i
      ring
    change smooth p (terminal 0 x z x) ≤ smooth p z + 54*p*0
    simp [ht]
  | succ k ih =>
    rw [chain_succ,cost_succ]
    have he (a : Mark n) (y : State n) :
        terminal (k+1) x z y = terminal k (update x a) (jumped k x z a) y := by
      ext i
      rw [terminal,terminal,jumped,dev_step k x i y a]
      ring
    have hu := (jobs n).mono fun a => ih (update x a) (jumped k x z a)
    rw [Avg.add,Avg.scale] at hu
    have hh (a : Mark n) : chain k (update x a) (fun y => smooth p (terminal (k+1) x z y)) =
        chain k (update x a) (fun y => smooth p (terminal k (update x a) (jumped k x z a) y)) :=
      Avg.eq _ fun y => congrArg _ (he a y)
    simp only [hh]
    linarith only [hu,smooth_increment hn hp hc k x z]

theorem smooth_gap (hp : 0 < p) (m : ℕ) (x y : State n) :
    gap y ^ 2 ≤ 3 * meanRange m x ^ 2 + 6 * smooth p (terminal m x 0 y) := by
  obtain ⟨i,j,e⟩ := gap_pair y
  have hm : chain m x (load i) - chain m x (load j) ≤ meanRange m x :=
    (le_sup' (fun j => chain m x (load i) - chain m x (load j)) (mem_univ j)).trans
    (le_sup' (fun i => univ.sup' univ_nonempty (fun j =>
      chain m x (load i) - chain m x (load j))) (mem_univ i))
  let z := terminal m x 0 y
  have he : gap y ≤ meanRange m x + z i - z j := by
    simp only [z,terminal,Pi.zero_apply,dev]
    linarith only [hm,e]
  refine (pow_le_pow_left₀ (gap_nonneg y) he 2).trans ?_
  linarith only [smooth_dominates hp z i,smooth_dominates hp z j,
    sq_nonneg (meanRange m x - z i),sq_nonneg (meanRange m x + z j),sq_nonneg (z i + z j)]

def gap2 (x : State n) := gap x ^ 2

theorem square_bound (hn : 3 ≤ n) (hp : 0 < p) (hc : (n:ℝ) ≤ 3^p)
    (m : ℕ) (x : State n) :
    chain m x gap2 ≤ 3 * meanRange m x ^ 2 + 72*(p:ℝ)^2 + (324*p)*cost budget m x := by
  have ht := (chain m x).mono (smooth_gap hp m x)
  rw [Avg.add,Avg.const,Avg.scale] at ht
  unfold gap2
  linarith only [ht,smooth_walk hn hp hc m x 0,smooth_zero hp hc]

end
end RingGap
