import Early

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def slope (i : Fin n) (x : State n) := load i x - load (i+1) x
def variation (x : State n) := ∑ i, |slope i x|
def mass (x : State n) := ∑ i, load i x
def quad (x : State n) := ∑ i, (load i x)^2
def V (x : State n) := n * quad x - (mass x)^2

omit [NeZero n] in
theorem load_job (x : State n) (j i : Fin n) :
    load i (addJob x j) = load i x + if i = j then 1 else 0 := by
  simp [load,addJob,apply_ite Int.cast]

omit [NeZero n] in
theorem mass_job (x : State n) (j : Fin n) : mass (addJob x j) = mass x + 1 := by
  simp [mass,load_job,sum_add_distrib]

omit [NeZero n] in
theorem quad_job (x : State n) (j : Fin n) :
    quad (addJob x j) = quad x + 2 * load j x + 1 := by
  simp [quad,load_job,add_sq, mul_ite, ite_pow, sum_add_distrib]

omit [NeZero n] in
theorem V_job (x : State n) (j : Fin n) :
    V (addJob x j) = V x + n - 1 + 2*n*load j x - 2*mass x := by
  rw [V,quad_job,mass_job,V]
  ring

omit [NeZero n] in
theorem V_pos (x : State n) : 0 ≤ V x := by
  apply sub_nonneg.mpr
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin n)) (r := fun i => load i x)
    (f := fun _ => (1:ℝ)) (g := fun j => (load j x)^2)
    (by simp) (fun _ _ => sq_nonneg _) (by simp)
  simpa [mass,quad] using h

theorem picked (x : State n) (i : Fin n) (b : Bool) :
    2*load (pick x (i,b)) x = load i x + load (i+1) x - |slope i x| := by
  simp only [pick,slope,load]
  split
  next h =>
    have hh : (x i:ℝ) ≤ x (i+1) := by exact_mod_cast (show x i ≤ x (i+1) by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
  next h =>
    have hh : (x (i+1):ℝ) ≤ x i := by exact_mod_cast (show x (i+1) ≤ x i by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    ring

theorem mean_picked (x : State n) :
    jobs n (fun a => 2*n*load (pick x a) x) = 2*mass x - variation x := by
  have hn := NeZero.pos n
  have hsum : ∑ i, load (i+1) x = mass x := Equiv.sum_comp (Equiv.addRight 1) (fun j => load j x)
  rw [jobs_sum,div_eq_iff (by positivity)]
  calc
    _ = ∑ i, (2*n) * (load i x + load (i+1) x - |slope i x|) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, ← picked x i true]
      linarith only [congrArg (fun y => (n:ℝ)*y) ((picked x i true).trans (picked x i false).symm)]
    _ = _ := by
      rw [← mul_sum,sum_sub_distrib,sum_add_distrib,hsum]
      unfold mass variation
      ring

theorem drift (x : State n) :
    chain 1 x V = V x + n - 1 - variation x := by
  change jobs n (fun a => V (addJob x (pick x a))) = _
  simp only [V_job]
  rw [Avg.sub,Avg.add,Avg.const,Avg.const,mean_picked]
  ring

theorem gap_nonneg (x : State n) : 0 ≤ gap x := by
  simpa using pair_le_gap x 0 0

open scoped Fin.NatCast in
theorem gap_variation (x : State n) : gap x ≤ variation x := by
  obtain ⟨i,j,he⟩ := gap_pair x
  let d := (j-i).val
  have step (k : ℕ) :
      load i x - load (i+(Nat.cast k : Fin n)) x ≤ ∑ l ∈ range k, |slope (i+(Nat.cast l : Fin n)) x| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ,← add_assoc]
      have h := le_abs_self (slope (i+(Nat.cast k : Fin n)) x)
      unfold slope at *
      linarith only [ih,h]
  have hs := step d
  rw [show i+(Nat.cast d : Fin n) = j by simp [d]] at hs
  rw [he]
  apply hs.trans
  have inj : Set.InjOn (fun l : ℕ => i+(Nat.cast l : Fin n)) ↑(range d) := by
    intro k hk l hl heq
    have hk' := lt_trans (mem_range.mp hk) (j-i).isLt
    have hl' := lt_trans (mem_range.mp hl) (j-i).isLt
    have he' := congrArg Fin.val (add_left_cancel heq)
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt hk',Nat.mod_eq_of_lt hl'] using he'
  rw [← sum_image (f := fun z => |slope z x|) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

end
end RingGap
