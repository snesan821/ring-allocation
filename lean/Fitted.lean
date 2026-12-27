import Rates

/-! Projection onto one-sided difference constraints, for any subset of edges.
Minimize the dual quadratic in a compact box. A single edge perturbation
then supplies feasibility and complementary slackness. -/
namespace RingGap.Fit
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

abbrev Field (n : ℕ) := Fin n → ℝ

def residual (w : Field n) (i : Fin n) := w i - w (i-1)
def fitted (x : State n) (w : Field n) (i : Fin n) := load i x - residual w i
def obj (x : State n) (a : ℝ) (w : Field n) :=
  ∑ i, (fitted x w i ^ 2 + 2*a*w i)

structure Certificate (E : Finset (Fin n)) (a : ℝ) (x : State n) (w : Field n) : Prop where
  pos : ∀ i, 0 ≤ w i
  off : ∀ i ∉ E, w i = 0
  bound : ∀ i ∈ E, fitted x w i - fitted x w (i+1) ≤ a
  active : ∀ i, 0 < w i → fitted x w i - fitted x w (i+1) = a

def bump (w : Field n) (i : Fin n) (t : ℝ) : Field n :=
  fun j => w j + if j = i then t else 0

theorem perturb (hn : 3 ≤ n) (x : State n) (a : ℝ) (w : Field n) (i : Fin n) (t : ℝ) :
    obj x a (bump w i t) = obj x a w + 2*t*(t+a-(fitted x w i - fitted x w (i+1))) := by
  have each (j : Fin n) :
      fitted x (bump w i t) j ^ 2 + 2*a*bump w i t j =
      fitted x w j ^ 2 + 2*a*w j +
      (if j = i then t^2 + 2*t*(a-fitted x w j) else 0) +
      (if j = i+1 then t^2 + 2*t*fitted x w j else 0) := by
    simp only [fitted,residual,bump,sub_eq_iff_eq_add]
    have hi := next_ne hn i
    split_ifs <;> first | ring1 | grind
  simp only [obj,each,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  ring

theorem exists_certificate (hn : 3 ≤ n) (E : Finset (Fin n)) {a : ℝ}
    (ha : 0 < a) (x : State n) : ∃ w, Certificate E a x w := by
  let B := obj x a 0 / (2*a) + 1
  have h0 : 0 ≤ obj x a 0 := by
    simp only [obj,Pi.zero_apply,mul_zero,add_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 < B := by unfold B; positivity
  let cap : Field n := fun j => if j ∈ E then B else 0
  have zero : (0 : Field n) ∈ Set.Icc 0 cap :=
    ⟨le_rfl,fun j => by simp [cap]; split <;> linarith⟩
  have cont : Continuous (obj x a) := by unfold obj fitted residual; fun_prop
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMinOn ⟨_,zero⟩ cont.continuousOn
  have pos : ∀ i, 0 ≤ w i := hw.1
  have off : ∀ i ∉ E, w i = 0 := by
    intro i hi
    exact le_antisymm (by simpa [cap,hi] using hw.2 i) (pos i)
  have room (i : Fin n) : w i < B := by
    have h : 2*a*w i ≤ obj x a 0 := calc
      _ ≤ fitted x w i ^ 2 + 2*a*w i := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ obj x a w := single_le_sum (f := fun j => fitted x w j ^ 2 + 2*a*w j)
          (fun j _ => add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (pos j))) (mem_univ i)
      _ ≤ _ := hm zero
    have hh := (le_div_iff₀' (by positivity : 0 < 2*a)).mpr h
    unfold B
    linarith
  have test (i : Fin n) (hi : i ∈ E) (t : ℝ) (lo : 0 ≤ w i+t) (up : w i+t ≤ B) :
      0 ≤ t*(t+a-(fitted x w i-fitted x w (i+1))) := by
    have ht : bump w i t ∈ Set.Icc 0 cap := by
      constructor
      · intro j
        by_cases h : j = i
        · simpa [bump,h] using lo
        · simpa [bump,h] using pos j
      · intro j
        by_cases h : j = i
        · simpa [bump,h,cap,hi] using up
        · simpa [bump,h] using hw.2 j
    have h := hm ht
    change obj x a w ≤ obj x a (bump w i t) at h
    rw [perturb hn] at h
    linarith
  have bound (i : Fin n) (hi : i ∈ E) : fitted x w i - fitted x w (i+1) ≤ a := by
    by_contra! h
    let t := min (B-w i) ((fitted x w i-fitted x w (i+1)-a)/2)
    have ht : 0 < t := lt_min (by linarith [room i]) (by linarith)
    have h1 : t ≤ B-w i := min_le_left _ _
    have h2 : t ≤ (fitted x w i-fitted x w (i+1)-a)/2 := min_le_right _ _
    exact (test i hi t (by linarith [pos i]) (by linarith)).not_gt
      (mul_neg_of_pos_of_neg ht (by linarith))
  refine ⟨w,pos,off,bound,?_⟩
  intro i hp
  have hi : i ∈ E := by by_contra h; linarith [off i h]
  refine le_antisymm (bound i hi) ?_
  by_contra! h
  let t := min (w i) ((a-(fitted x w i-fitted x w (i+1)))/2)
  have ht : 0 < t := lt_min hp (by linarith)
  have h1 : t ≤ w i := min_le_left _ _
  have h2 : t ≤ (a-(fitted x w i-fitted x w (i+1)))/2 := min_le_right _ _
  exact (test i hi (-t) (by linarith) (by linarith [room i])).not_gt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (by linarith))

end
end RingGap.Fit
