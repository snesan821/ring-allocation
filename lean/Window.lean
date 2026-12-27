import Product

/-! A moving interval replaces the partition scan. Its mass is the weight
in the boundary argument. Across all rows the weights sum to its length. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def pos (i : Mark n) := 2*i.1.val + if i.2 then 1 else 0

omit [NeZero n] in
theorem pos_lt (i : Mark n) : pos i < 2*n := by unfold pos; split <;> omega

theorem pos_step (hn : 3 ≤ n) (i : Mark n) :
    pos (around i) = (pos i + 1) % (2*n) := by
  obtain ⟨v,_|_⟩ := i
  · simp [pos,around,Nat.mod_eq_of_lt (show 2*v.val+1 < 2*n by omega)]
  change 2*(v+1 : Fin n).val + 0 = (2*v.val+1+1) % (2*n)
  rw [add_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases h : v.val+1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show v.val+1 = n by omega, show 2*v.val+1+1 = 2*n by omega]
    simp

theorem pos_pow (hn : 3 ≤ n) (i : Mark n) (k : ℕ) :
    pos ((around ^ k) i) = (pos i + k) % (2*n) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (pos_lt i)]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, pos_step hn, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem mod_inj {a k l m : ℕ} (ha : a < m) (hk : k < m) (hl : l < m)
    (h : (a+k)%m = (a+l)%m) : k = l := by
  have aux (j : ℕ) (hj : j < m) : (a+j)%m = if a+j < m then a+j else a+j-m := by
    split
    next h' => exact Nat.mod_eq_of_lt h'
    next h' => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [aux k hk,aux l hl] at h
  split_ifs at h <;> omega

def localMass (R : ℕ) (f : Row n) (i : Mark n) :=
  ∑ k ∈ range R, f ((around ^ k).symm i)

omit [NeZero n] in
theorem part_mass {R : ℕ} {f : Row n} (hf : Law f) (g : ℕ → Mark n)
    (hg : Set.InjOn g ↑(range R)) : (∑ k ∈ range R, f (g k)) ≤ 1 := by
  rw [← sum_image hg, ← hf.mass]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf.pos i)

theorem local_unit (hn : 3 ≤ n) {R : ℕ} (hR : R ≤ 2*n) (f : Row n) (hf : Law f)
    (i : Mark n) : 0 ≤ localMass R f i ∧ localMass R f i ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => hf.pos _, part_mass hf (fun k => (around ^ k).symm i) ?_⟩
  intro k hk l hl e
  let j := (around ^ l).symm i
  have hj : (around ^ k) j = (around ^ l) j := by
    change (around ^ k).symm i = (around ^ l).symm i at e
    simp only [j, ← e, Equiv.apply_symm_apply]
    rw [e, Equiv.apply_symm_apply]
  apply mod_inj (pos_lt j) (lt_of_lt_of_le (mem_range.mp hk) hR) (lt_of_lt_of_le (mem_range.mp hl) hR)
  rw [← pos_pow hn, ← pos_pow hn, hj]

theorem local_sum {J : Type} [Fintype J] (R : ℕ) (G : J → Row n)
    (h : ∀ i, ∑ j, G j i = 1) (i : Mark n) : ∑ j, localMass R (G j) i ≤ (R : ℝ) := by
  unfold localMass
  rw [sum_comm]
  simp [h]

theorem walk (f : Row n) (i : Mark n) (k : ℕ) :
    f i ≤ f ((around ^ k) i) + ∑ l ∈ range k, diff around f ((around ^ l) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ',Equiv.Perm.mul_apply]
    simp only [diff] at *
    linarith [neg_le_abs (f (around ((around ^ k) i)) - f ((around ^ k) i))]

theorem window (hn : 3 ≤ n) {R : ℕ} (hp : 0 < R) (hr : R ≤ 2*n)
    (f : Row n) (hf : Law f) (i : Mark n) :
    f i ≤ 1/(R:ℝ) + ∑ k ∈ range R, diff around f ((around ^ k) i) := by
  let D := ∑ k ∈ range R, diff around f ((around ^ k) i)
  have h : ∑ _k ∈ range R, (f i - D) ≤ ∑ k ∈ range R, f ((around ^ k) i) := by
    refine sum_le_sum fun k hk => ?_
    have h' : ∑ l ∈ range k, diff around f ((around ^ l) i) ≤ D :=
      sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hk).le) (fun _ _ _ => abs_nonneg _)
    linarith [walk f i k]
  have h' : ∑ k ∈ range R, f ((around ^ k) i) ≤ 1 := by
    apply part_mass hf (fun k => (around ^ k) i)
    intro k hk l hl e
    apply mod_inj (pos_lt i) (lt_of_lt_of_le (mem_range.mp hk) hr) (lt_of_lt_of_le (mem_range.mp hl) hr)
    dsimp only at e
    rw [← pos_pow hn, ← pos_pow hn, e]
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at h
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity : (0:ℝ) < R)).mpr (h.trans h'))

end
end RingGap
