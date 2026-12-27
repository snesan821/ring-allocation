import Slots

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n] (x : State n) (f : Mark n → ℝ)
  {v : Fin n} {i j k : Mark n}

private theorem first (hi : pick x i = v) (hj : pick x j = v) (e : around i = j) :
    bill around (pick x) f i ≤ |f i - mean (pick x) f v| - |f j - f i| := by
  simp only [bill, hit, diff, proj, e, hi, hj, ↓reduceIte]
  split <;> linarith [abs_nonneg (f i - mean (pick x) f v)]

private theorem middle (hi : pick x i = v) (hj : pick x j = v) (hk : pick x k = v)
    (e : around i = j) (e' : around j = k) :
    bill around (pick x) f j = -|f k - f j| := by
  simp [bill, hit, diff, around.symm_apply_eq.mpr e.symm, e', hi, hj, hk]

private theorem last (hi : pick x i = v) (hj : pick x j = v) (e : around i = j) :
    bill around (pick x) f j ≤ |f j - mean (pick x) f v| := by
  simp only [bill, hit, diff, proj, around.symm_apply_eq.mpr e.symm, hi, hj, ↓reduceIte]
  split <;> linarith [abs_nonneg (f j - mean (pick x) f v), abs_nonneg (f (around j) - f j)]

private theorem single (hi : pick x i = v) (he : f i = mean (pick x) f v) :
    bill around (pick x) f i ≤ 0 := by
  simp only [bill, diff, proj, hi, he, sub_self, abs_zero, ite_self, zero_add]
  split
  · exact neg_nonpos.mpr (abs_nonneg _)
  · exact le_rfl

private theorem two (a b m : ℝ) (h : a+b = 2*m) :
    |a-m|+|b-m| ≤ |b-a| := by
  rcases abs_cases (a-m) with ha|ha <;> rcases abs_cases (b-m) with hb|hb <;>
    linarith [le_abs_self (b-a), neg_le_abs (b-a)]

private theorem three (a b c m : ℝ) (h : a+b+c = 3*m) :
    |a-m|+|c-m| ≤ |b-a|+|c-b| := by
  rcases abs_cases (a-m) with ha|ha <;> rcases abs_cases (c-m) with hc|hc <;>
    linarith [le_abs_self (b-a), neg_le_abs (b-a), le_abs_self (c-b), neg_le_abs (c-b)]

private theorem four (a b c d m : ℝ) (h : a+b+c+d = 4*m) :
    |a-m|+|d-m| ≤ |b-a|+|c-b|+|d-c| := by
  rcases abs_cases (a-m) with ha|ha <;> rcases abs_cases (d-m) with hd|hd <;>
    linarith [le_abs_self (b-a), neg_le_abs (b-a), le_abs_self (c-b), neg_le_abs (c-b),
      le_abs_self (d-c), neg_le_abs (d-c)]

set_option maxHeartbeats 800000 in
theorem end_budget (hn : 3 ≤ n) (v : Fin n) :
    ∑ i ∈ cell (pick x) v, bill around (pick x) f i ≤ 0 := by
  let a : Mark n := (v-1,false)
  let b : Mark n := (v-1,true)
  let c : Mark n := (v,false)
  let d : Mark n := (v,true)
  let m := mean (pick x) f v
  have e : around a = b := rfl
  have g : around b = c := by simp [around,b,c]
  have j : around c = d := rfl
  have h : (∑ i ∈ cell (pick x) v, f i) = (∑ _i ∈ cell (pick x) v, (1:ℝ)) * m := by
    rw [cell_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [slots hn, slots hn] at h
  rw [slots hn]
  obtain ⟨l,r⟩ := slot_shape hn x v
  have left : (pick x a ≠ v ∧ pick x b ≠ v) ∨
      (pick x a ≠ v ∧ pick x b = v) ∨ (pick x a = v ∧ pick x b = v) := by
    by_cases ha : pick x a = v
    · exact .inr (.inr ⟨ha,l ha⟩)
    by_cases hb : pick x b = v
    · exact .inr (.inl ⟨ha,hb⟩)
    · exact .inl ⟨ha,hb⟩
  have right : (pick x c ≠ v ∧ pick x d ≠ v) ∨
      (pick x c = v ∧ pick x d ≠ v) ∨ (pick x c = v ∧ pick x d = v) := by
    by_cases hd : pick x d = v
    · exact .inr (.inr ⟨r hd,hd⟩)
    by_cases hc : pick x c = v
    · exact .inr (.inl ⟨hc,hd⟩)
    · exact .inl ⟨hc,hd⟩
  rcases left with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases right with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩ <;>
    simp only [← show a = (v-1,false) from rfl, ← show b = (v-1,true) from rfl,
      ← show c = (v,false) from rfl, ← show d = (v,true) from rfl,
      ha,hb,hc,hd, ↓reduceIte, add_zero, zero_add, one_mul] at h ⊢
  · exact le_rfl
  · exact single x f hc h
  · linarith [first x f hc hd j, last x f hc hd j, two (f c) (f d) m (by linarith)]
  · exact single x f hb h
  · linarith [first x f hb hc g, last x f hb hc g, two (f b) (f c) m (by linarith)]
  · linarith [first x f hb hc g, middle x f hb hc hd g j, last x f hc hd j,
      three (f b) (f c) (f d) m (by linarith)]
  · linarith [first x f ha hb e, last x f ha hb e, two (f a) (f b) m (by linarith)]
  · linarith [first x f ha hb e, middle x f ha hb hc e g, last x f hb hc g,
      three (f a) (f b) (f c) m (by linarith)]
  · linarith [first x f ha hb e, middle x f ha hb hc e g, middle x f hb hc hd g j,
      last x f hc hd j, four (f a) (f b) (f c) (f d) m (by linarith)]

end
end RingGap
