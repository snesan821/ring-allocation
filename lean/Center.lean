import Holds

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

abbrev Vec (n : ℕ) := Fin n → ℝ

def Z (x : State n) (i : Fin n) := load i x - mass x / n
def norm2 (v : Vec n) := ∑ i, (v i)^2
def distance (x y : State n) := norm2 (Z x - Z y)
def sqM (E : Avg (State n)) := E (fun x => norm2 (Z x))

def avgVec {α : Type} (E : Avg α) (z : α → Vec n) : Vec n := fun i => E fun a => z a i

omit [NeZero n] in
theorem norm2_pos (v : Vec n) : 0 ≤ norm2 v := sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero n] in
theorem norm2_swap (u v : Vec n) : norm2 (u-v) = norm2 (v-u) := by
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

omit [NeZero n] in
theorem norm2_jensen {α : Type} (E : Avg α) (z : α → Vec n) :
    norm2 (avgVec E z) ≤ E (fun x => norm2 (z x)) := by
  unfold norm2 avgVec
  rw [Avg.sum]
  exact sum_le_sum fun i _ => E.sq _

theorem Z_zero (x : State n) : ∑ i, Z x i = 0 := by
  have hp := NeZero.pos n
  rw [show Z x = fun i => load i x - mass x/n from rfl,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  exact sub_self _

theorem Z_sq (x : State n) : (n:ℝ) * norm2 (Z x) = V x := by
  have hp := NeZero.pos n
  simp only [norm2,Z,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_mul,← mul_sum]
  unfold V quad mass
  field_simp
  ring

theorem Z_shift (x y : State n) (v : Fin n) :
    distance (addJob x v) y = distance x y + (1-1/(n:ℝ)) + 2 * (Z x v - Z y v) := by
  have hp := NeZero.pos n
  let g := Z x - Z y
  have hg : ∑ i, g i = 0 := by simp [g,sum_sub_distrib,Z_zero]
  let r := (1:ℝ)/n
  have he (i) : (Z (addJob x v) i - Z y i)^2 =
      (g i)^2 - 2*r*g i + r^2 + if i = v then (1-2*r)+2*g v else 0 := by
    simp only [g,r,Z,load_job,mass_job,add_div,Pi.sub_apply]
    split
    next h => subst i; ring
    next => ring
  unfold distance norm2
  simp only [Pi.sub_apply,he,sum_add_distrib,sum_sub_distrib,← mul_sum,hg,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,↓reduceIte]
  have hs : ∑ i, g i ^ 2 = ∑ i, (Z x i - Z y i)^2 := rfl
  rw [hs]
  change _ = _ + _ + 2 * g v
  unfold r
  field_simp
  ring

omit [NeZero n] in
theorem distance_symm (x y : State n) : distance x y = distance y x := norm2_swap _ _

theorem Z_diff (i : Fin n) (x : State n) : Z x i - Z x (i+1) = slope i x := by
  unfold Z slope
  ring

omit [NeZero n] in
theorem mean_sub (E : Avg (State n)) (i j : Fin n) :
    avgVec E Z i - avgVec E Z j = E (load i) - E (load j) := by
  simp only [avgVec,Z,Avg.sub]
  ring

end
end RingGap
