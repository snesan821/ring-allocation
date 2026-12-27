import SiblingWeight

namespace RingGap.Sharp
noncomputable section
open Finset Fit
open scoped Fin.NatCast
variable {n l : ℕ} [NeZero n]

theorem visits_support {u v : Fin n} (h : visits u l v ≠ 0) :
    ∃ t < l, site u t = v := by
  by_contra! h'
  exact h (sum_eq_zero fun i hi => by simp [point,h' i (mem_range.mp hi)])

theorem sibling_support {u v : Fin n} (h : sibling u l v ≠ 0) :
    ∃ t < 2*l, site u t = v := by
  by_cases hv : visits u l v = 0
  · have hh : visits (site u l) l v ≠ 0 := fun he => by simp [sibling,hv,he] at h
    obtain ⟨t,ht,rfl⟩ := visits_support hh
    exact ⟨l+t,by omega,site_add _ _ _⟩
  obtain ⟨t,ht,he⟩ := visits_support hv
  exact ⟨t,by omega,he⟩

theorem around_even (u : Fin n) (t : ℕ) :
    (around ^ (2*t)) (u,false) = (site u t,false) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,site_succ]
    rfl

def arcLength (n l : ℕ) := min (2*n) (6*l)

theorem arc_support {u : Fin n} {t : ℕ} (ht : t ≤ 2*l) (b : Bool) (hl : 0 < l) :
    ∃ k ≤ arcLength n l, (around ^ k) (u,false) = (site u t,b) := by
  let s := t % n
  have hs : s < n := Nat.mod_lt _ (NeZero.pos n)
  have h0 : s ≤ t := Nat.mod_le _ _
  have he : site u s = site u t := by
    unfold site
    congr 1
    ext
    simp [Fin.val_natCast,s]
  cases b with
  | false => exact ⟨2*s,by unfold arcLength; omega,by rw [around_even,he]⟩
  | true =>
    refine ⟨2*s+1,by unfold arcLength; omega,?_⟩
    rw [pow_succ',Equiv.Perm.mul_apply,around_even,he]
    rfl

theorem chosen_arc (hl : 0 < l) (u : Fin n) (x : State n) (i : Mark n)
    (h : sibling u l (pick x i) ≠ 0) :
    ∃ k ≤ arcLength n l, (around ^ k) (u-1,false) = i := by
  obtain ⟨t,ht,he⟩ := sibling_support h
  obtain ⟨v,b⟩ := i
  rw [pick] at he
  split at he
  · have hh : site (u-1) (t+1) = v := by
      change site u t = v at he
      rw [site_succ,← he,site,site]; abel
    rw [← hh]
    exact arc_support (by omega) b hl
  have hh : site (u-1) t = v := by
    change site u t = v+1 at he
    unfold site at he ⊢
    exact (show u-1+(t:Fin n) = u+(t:Fin n)-1 by abel).trans
      (by rw [he,add_sub_cancel_right])
  rw [← hh]
  exact arc_support (by omega) b hl

end
end RingGap.Sharp
