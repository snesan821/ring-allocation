import Crossing

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem cut_swap (hn : 3 ≤ n) {p : PairState n} (hq : ¬opp p)
    (i : Mark n) (hm : pick p.1 i ≠ pick p.2 i) :
    cuts (same p i) (lo p i) i ∧ depth (same p i) i = 0 := by
  have hu := quiet_unit hq hm
  have hne := ends_ne hn i
  by_cases hx : grade i p.1 ≤ 0 <;> by_cases hy : grade i p.2 ≤ 0 <;>
    simp only [grade_pick,hx,hy,↓reduceIte] at hm
  · contradiction
  · simp only [depth,cuts,lo,hi,same,joint,deltaW,update,Pi.sub_apply,addJob,
      grade_pick,hx,hy,hne,hne.symm,↓reduceIte,abs_eq_max_neg] at hu ⊢
    simp only [grade,addJob,hne,hne.symm,↓reduceIte] at hx hy ⊢
    omega
  · simp only [depth,cuts,lo,hi,same,joint,deltaW,update,Pi.sub_apply,addJob,
      grade_pick,hx,hy,hne,hne.symm,↓reduceIte,abs_eq_max_neg] at hu ⊢
    simp only [grade,addJob,hne,hne.symm,↓reduceIte] at hx hy ⊢
    omega
  · contradiction

theorem side_same {p : PairState n} (hq : ¬opp p) {i : Mark n}
    (hm : pick p.1 i ≠ pick p.2 i) {h : ℤ} (hh : h ≠ lo p i) (v : Fin n) :
    deltaW (same p i) v ≤ h ↔ deltaW p v ≤ h := by
  have hu := quiet_unit hq hm
  unfold hi lo at hu
  unfold lo at hh
  rw [same,diff_joint,transfer,addJob]
  by_cases hx : v = pick p.1 i
  · subst v
    simp only [hm,↓reduceIte]
    omega
  by_cases hy : v = pick p.2 i
  · subst v
    simp only [hm.symm,↓reduceIte]
    omega
  simp [hx,hy]

theorem cut_next (hn : 3 ≤ n) {p : PairState n} (hq : ¬opp p)
    {h : ℤ} {i : Mark n} (hc : cuts p h i) (a : Mark n) :
    ∃ j, cuts (same p a) h j ∧ depth (same p a) j ≤ depth (same p a) i := by
  by_cases hm : pick p.1 a = pick p.2 a
  · exact ⟨i,by rwa [cuts,diff_same p a hm],le_rfl⟩
  by_cases hh : h = lo p a
  · subst h
    have hs := cut_swap hn hq a hm
    exact ⟨a,hs.1,hs.2.le.trans (depth_zero_le _ _)⟩
  refine ⟨i,?_,le_rfl⟩
  simp only [cuts,← not_le,side_same hq hm hh] at hc ⊢
  exact hc

end
end RingGap
