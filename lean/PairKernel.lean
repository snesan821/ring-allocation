import Exchange

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

open scoped Classical

def dropJ (p : PairState n) (q : Equiv.Perm (Mark n)) (i : Mark n) : ℝ :=
  J p - J (joint p i (q i))

theorem id_drop (p : PairState n) (i : Mark n) :
    0 ≤ dropJ p 1 i := by
  change 0 ≤ J p - J (same p i)
  have h := J_same p i
  split at h <;> linarith

theorem perm_exists (p : PairState n) (h : opp p) :
    ∃ q : Equiv.Perm (Mark n), 4 ≤ ∑ i, dropJ p q i := by
  rcases h with ⟨i,hi⟩|⟨i,j,hij⟩
  · refine ⟨1,le_trans ?_ (single_le_sum (f := dropJ p 1) (fun a _ => id_drop p a) (mem_univ i))⟩
    change 4 ≤ J p - J (same p i)
    have ht := J_same p i
    rw [ite_eq_left hi] at ht
    linarith
  · have hne : i ≠ j := by
      intro he
      subst j
      unfold exchange at hij
      omega
    let q := Equiv.swap i j
    refine ⟨q,?_⟩
    have hl : ∑ k ∈ ({i,j} : Finset (Mark n)), dropJ p q k ≤ ∑ k, dropJ p q k := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      unfold dropJ q
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      exact id_drop p k
    refine le_trans ?_ hl
    simp [hne,dropJ,q]
    linarith only [J_exchange p i j hij]

def partner (p : PairState n) : Equiv.Perm (Mark n) :=
  if h : opp p then (perm_exists p h).choose else 1

def paired (p : PairState n) := (jobs n).map fun i => joint p i (partner p i)

theorem paired_quiet (p : PairState n) (h : ¬ opp p) (f : PairState n → ℝ) :
    paired p f = jobs n (fun i => f (same p i)) := by
  simp [paired,partner,h,Avg.map,same]
  rfl

theorem paired_drop (p : PairState n) (h : opp p) : 2 ≤ n * (J p - paired p J) := by
  have hh : 4 ≤ ∑ i, dropJ p (partner p) i := by
    rw [partner,dite_eq_left h]
    exact (perm_exists p h).choose_spec
  have he : J p - paired p J = jobs n (dropJ p (partner p)) := by
    unfold dropJ
    rw [Avg.sub,Avg.const]
    rfl
  have hn := NeZero.pos n
  rw [he,jobs_sum,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]

theorem paired_first (p : PairState n) (f : State n → ℝ) :
    paired p (fun z => f z.1) = chain 1 p.1 f := rfl

theorem paired_second (p : PairState n) (f : State n → ℝ) :
    paired p (fun z => f z.2) = chain 1 p.2 f :=
  jobs_relabel (partner p) (fun i => f (update p.2 i))

theorem paired_left (k : ℕ) (p : PairState n) (f : State n → ℝ) :
    evolve paired k p (fun z => f z.1) = chain k p.1 f :=
  marginal _ chain Prod.fst paired_first (fun _ _ => rfl) (fun k => compose k 1) k p f

theorem paired_right (k : ℕ) (p : PairState n) (f : State n → ℝ) :
    evolve paired k p (fun z => f z.2) = chain k p.2 f :=
  marginal _ chain Prod.snd paired_second (fun _ _ => rfl) (fun k => compose k 1) k p f

end
end RingGap
