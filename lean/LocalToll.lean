import WaitControl
import LocalProduct

namespace RingGap.Sharp
noncomputable section
open Finset Arc
variable {n : ℕ} [NeZero n] {R L : ℝ} {z : Row n}

structure Weight (R : ℝ) (z : Row n) : Prop where
  unit : ∀ i, 0 ≤ z i ∧ z i ≤ 1
  mass : ∑ i, z i ≤ R

omit [NeZero n] in
theorem Weight.charge (hz : Weight R z) (a : Row n) (T : ℕ) :
    ∑ i, z i*(a i+1) ≤ R*(T+1:ℝ) + excess T a := by
  have hi (i) : z i*(a i+1) ≤ z i*(T+1:ℝ) + max (a i-T) 0 := by
    have he := mul_le_mul_of_nonneg_left (le_max_left (a i-T) 0) (hz.unit i).1
    linarith only [he,mul_le_of_le_one_left (le_max_right (a i-T) 0) (hz.unit i).2]
  have hu := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,← sum_mul] at hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right hz.mass (by positivity)) le_rfl)

def assess (z f : Row n) := ∑ i, z i * diff around f i

theorem toll_aux (hn : 3 ≤ n) (hl : 0 ≤ L) (T : ℕ)
    (xs : List (State n)) (Z : ℕ → Row n) (hz : ∀ j, Weight R (Z j))
    {f a w : Row n} (hf : Law f) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ L) :
    L * (∑ j ∈ range xs.length, assess (Z j) (pass (xs.take j) f)) ≤
      bank L f w + 129 * (xs.length* (R*(T+1:ℝ)) + penalty T xs a) := by
  induction xs generalizing f a w Z with
  | nil => simpa [penalty] using bank_nonnegative L f w
  | cons x xs ih =>
    have h (i) : 0 ≤ advance x L a w (Z 0) i ∧ advance x L a w (Z 0) i ≤ age x a i ∧
        advance x L a w (Z 0) i ≤ L := by
      obtain ⟨h1,h2,h3⟩ := hw i
      obtain ⟨h4,h5⟩ := (hz 0).unit i
      simp only [advance,age,older]
      split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith [ha i]
    have hu := ih (fun j => Z (j+1)) (fun _ => hz _) (hf.step x) (age_nonneg ha x) h
    have ht := one hn x hl hf ha hw (hz 0).unit
    have he : Arc.bill L f a (Z 0) =
        L*assess (Z 0) f - 129*∑ i, Z 0 i*(a i+1) := by
      simp only [Arc.bill,assess,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [he] at ht
    rw [List.length_cons,sum_range_succ',Nat.cast_succ,penalty]
    simp only [List.take_succ_cons,List.take_zero,pass]
    linarith only [ht,hu,(hz 0).charge a T]

def fee (T : ℕ) (R : ℝ) (xs : List (State n)) :=
  xs.length*(R*(T+1:ℝ)) + longRuns T xs

theorem local_toll (hn : 3 ≤ n) (hl : 0 ≤ L) (T : ℕ)
    (xs : List (State n)) (Z : ℕ → Row n) (hz : ∀ j, Weight R (Z j))
    {f : Row n} (hf : Law f) :
    L * (∑ j ∈ range xs.length, assess (Z j) (pass (xs.take j) f)) ≤
      2*L^2*tv around f + 129 * fee T R xs := by
  have ht := toll_aux hn hl T xs Z hz hf (a := 0) (w := 0) (fun _ => le_rfl)
    (fun _ => ⟨le_rfl,le_rfl,hl⟩)
  simp only [bank,Pi.zero_apply,pot,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero,sum_const_zero] at ht
  unfold fee
  have hp : 0 ≤ tv around f := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [ht,penalty_le T xs,mul_le_mul_of_nonneg_left (energy_tv hn f hf)
    (sq_nonneg L),mul_nonneg (sq_nonneg L) hp]

end
end RingGap.Sharp
