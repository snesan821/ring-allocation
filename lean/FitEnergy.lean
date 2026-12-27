import Fitted

namespace RingGap.Fit
noncomputable section
open Finset
variable {n : ℕ} [NeZero n] {E : Finset (Fin n)} {a : ℝ} {x : State n} {w : Field n}

def err (w : Field n) := ∑ i, residual w i ^ 2

theorem parts (w u : Field n) :
    ∑ i, residual w i * u i = ∑ i, w i * (u i - u (i+1)) := by
  simp only [residual, sub_mul, mul_sub, sum_sub_distrib]
  have h := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => w (i-1) * u i)
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at h
  rw [h]

theorem normal (hw : Certificate E a x w) (y : Field n)
    (hy : ∀ i ∈ E, y i - y (i+1) ≤ a) :
    ∑ i, residual w i * (y i - fitted x w i) ≤ 0 := by
  rw [parts w (fun i => y i - fitted x w i)]
  apply sum_nonpos
  intro i _
  rcases (hw.pos i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  · have hi : i ∈ E := by by_contra hn; linarith [hw.off i hn]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [hw.active i hp,hy i hi])

theorem least (hw : Certificate E a x w) (y : Field n)
    (hy : ∀ i ∈ E, y i - y (i+1) ≤ a) :
    err w ≤ ∑ i, (load i x - y i)^2 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show residual w i ^ 2 - 2 * (residual w i * (y i - fitted x w i)) ≤
      (load i x - y i)^2 by
        unfold fitted
        linarith only [sq_nonneg (load i x - residual w i - y i)])
  rw [sum_sub_distrib,← mul_sum] at h
  unfold err
  linarith only [h,normal hw y hy]

theorem increment (hw : Certificate E a x w) {v : Fin n} {w' : Field n}
    (hv : Certificate E a (addJob x v) w') :
    2*residual w v ≤ err w' - err w ∧ err w' - err w ≤ 2*residual w v + 1 := by
  have h := normal hw _ hv.bound
  have h1 := least hv _ hw.bound
  have h2 : ∀ i, load i (addJob x v) - fitted x w i =
      residual w i + if i = v then 1 else 0 := by
    intro i; rw [fitted,load_job]; ring
  simp only [h2,add_sq,mul_ite,mul_one,mul_zero,ite_pow,sum_add_distrib,sum_ite_eq',
    mem_univ,↓reduceIte,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h1
  have h3 : ∀ i, residual w i * (fitted (addJob x v) w' i - fitted x w i) =
      (if i = v then residual w i else 0) + residual w i ^ 2 - residual w i * residual w' i := by
    intro i; rw [fitted, fitted,load_job]; split <;> ring
  simp only [h3,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at h
  have h4 := sum_nonneg (s := univ) (f := fun i =>
      residual w i ^ 2 + residual w' i ^ 2 - 2 * (residual w i * residual w' i))
    fun i _ => by linarith only [sq_nonneg (residual w i - residual w' i)]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at h4
  unfold err at *
  constructor <;> linarith only [h,h1,h4]

def touches (E : Finset (Fin n)) := E ∪ E.image (fun i => i+1)

theorem outside (hw : Certificate E a x w) {v : Fin n} (h : v ∉ touches E) :
    residual w v = 0 := by
  have h1 : v ∉ E := fun hv => h (mem_union_left _ hv)
  have h2 : v-1 ∉ E := fun hv => h (mem_union_right _ (mem_image.mpr
    ⟨v-1,hv,sub_add_cancel _ _⟩))
  rw [residual,hw.off v h1,hw.off _ h2,sub_zero]

theorem unchanged (hw : Certificate E a x w) {v : Fin n} (h : v ∉ touches E) :
    Certificate E a (addJob x v) w := by
  have he (i : Fin n) (hi : i ∈ E) :
      fitted (addJob x v) w i - fitted (addJob x v) w (i+1) =
      fitted x w i - fitted x w (i+1) := by
    have hl : i ≠ v := fun e => h (e ▸ mem_union_left _ hi)
    have hr : i+1 ≠ v := fun e => h (mem_union_right _ (mem_image.mpr ⟨i,hi,e⟩))
    simp [fitted,load_job,hl,hr]
  refine ⟨hw.pos,hw.off,fun i hi => (he i hi).trans_le (hw.bound i hi),?_⟩
  intro i hp
  have hi : i ∈ E := by by_contra hh; linarith [hw.off i hh]
  exact (he i hi).trans (hw.active i hp)

theorem unique_err (hw : Certificate E a x w) {u : Field n} (hu : Certificate E a x u) :
    err w = err u := by
  have hl (v b : Field n) (hv : Certificate E a x v) (hb : Certificate E a x b) :
      err v ≤ err b := by simpa [fitted,err] using least hv _ hb.bound
  exact le_antisymm (hl w u hw hu) (hl u w hu hw)

end
end RingGap.Fit
