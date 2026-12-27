import ContrastStep

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n r p : ℕ} [NeZero n] [NeZero r]

def endpoints (E : Avg (State n)) (m : ℕ) : Avg (PairState n) :=
  E.bind fun x => (chain m x).map (Prod.mk x)

def noiseVec (m : ℕ) (q : PairState n) : Vec n := fun i => dev m q.1 i q.2

def high (W : Fin r → Vec n) (z : Vec n) :=
  univ.sup' univ_nonempty fun i => |mix (W i) z|

def finish (W : Fin r → Vec n) (m : ℕ) (x : State n) (z : Vec r) (y : State n) : Vec r :=
  fun i => z i + mix (W i) (noiseVec m (x,y))

variable {B : ℕ → State n → ℝ} {W : Fin r → Vec n}

theorem walk (hp : 0 < p) (hc : (r:ℝ) ≤ 3^p) (h : ∀ i, Allowed B (W i))
    (m : ℕ) (x : State n) (z : Vec r) :
    chain m x (fun y => smooth p (finish W m x z y)) ≤
      smooth p z + (54*p)*cost B m x := by
  induction m generalizing x z with
  | zero =>
    have ht : finish W 0 x z x = z := by
      ext i
      simp [finish,mix,noiseVec,dev,chain,Avg.point]
    change smooth p (finish W 0 x z x) ≤ smooth p z + 54*p*0
    simp [ht]
  | succ k ih =>
    rw [chain_succ,cost_succ]
    have he (a : Mark n) (y : State n) :
        finish W (k+1) x z y = finish W k (update x a) (advance W k x z a) y := by
      ext i
      simp only [finish,advance,bump,mix,noiseVec,dev_step k x _ y a,mul_add,sum_add_distrib]
      ring
    have hu := (jobs n).mono fun a => ih (update x a) (advance W k x z a)
    rw [Avg.add,Avg.scale] at hu
    have hh (a : Mark n) : chain k (update x a) (fun y => smooth p (finish W (k+1) x z y)) =
        chain k (update x a) (fun y => smooth p (finish W k (update x a) (advance W k x z a) y)) :=
      Avg.eq _ fun y => congrArg _ (he a y)
    simp only [hh]
    linarith only [hu,increment hp hc h k x z]

theorem maximum (hp : 0 < p) (hc : (r:ℝ) ≤ 3^p) (h : ∀ i, Allowed B (W i))
    (m : ℕ) (E : Avg (State n)) :
    endpoints E m (fun q => high W (noiseVec m q)^2) ≤
      12*(p:ℝ)^2 + (54*p)*E (cost B m) := by
  have he (x : State n) : chain m x (fun y => high W (noiseVec m (x,y))^2) ≤
      12*(p:ℝ)^2 + (54*p)*cost B m x := by
    refine le_trans (Avg.mono _ ?_) ((walk hp hc h m x 0).trans
      (add_le_add (smooth_zero hp hc) le_rfl))
    intro y
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i => |mix (W i) (noiseVec m (x,y))|)
    rw [high,hi,sq_abs]
    simpa only [finish,Pi.zero_apply,zero_add] using smooth_dominates hp (finish W m x 0 y) i
  have ht := E.mono he
  rw [Avg.add,Avg.const,Avg.scale] at ht
  exact ht

end
end RingGap.Sharp
