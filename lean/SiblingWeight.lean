import ContrastMax

namespace RingGap.Sharp
noncomputable section
open Finset Fit Lift
variable {n l : ℕ} [NeZero n]

def point (u v : Fin n) : ℝ := if u = v then 1 else 0

def visits (u : Fin n) (l : ℕ) (v : Fin n) := ∑ t ∈ range l, point (site u t) v

def sibling (u : Fin n) (l : ℕ) (v : Fin n) :=
  (visits u l v - visits (site u l) l v)/(2*l)

def avg (u : Fin n) (l : ℕ) (z : Vec n) := (∑ t ∈ range l, z (site u t))/(l:ℝ)

omit [NeZero n] in
theorem point_nonneg (u v : Fin n) : 0 ≤ point u v := by unfold point; split <;> norm_num

theorem visits_pos (u : Fin n) (l : ℕ) (v : Fin n) : 0 ≤ visits u l v :=
  sum_nonneg fun _ _ => point_nonneg _ _

theorem visits_mass (u : Fin n) (l : ℕ) : ∑ v, visits u l v = l := by
  unfold visits
  rw [sum_comm]
  simp [point]

omit [NeZero n] in
theorem sum_quot (f : Fin n → ℝ) (c : ℝ) : ∑ i, f i/c = (∑ i, f i)/c := by
  simp only [div_eq_mul_inv,← sum_mul]

theorem sibling_total (u : Fin n) (l : ℕ) : ∑ v, sibling u l v = 0 := by
  simp only [sibling,sum_quot,sum_sub_distrib,visits_mass,sub_self,zero_div]

theorem sibling_norm (u : Fin n) (hl : 0 < l) : ∑ v, |sibling u l v| ≤ 1 := by
  simp only [sibling,abs_div,abs_of_pos (show 0 < 2*(l:ℝ) by positivity),sum_quot]
  rw [div_le_iff₀ (by positivity)]
  have he (v) : |visits u l v - visits (site u l) l v| ≤
      visits u l v + visits (site u l) l v := abs_sub_le_iff.mpr (by
    constructor <;> linarith only [visits_pos u l v,visits_pos (site u l) l v])
  refine (sum_le_sum fun v _ => he v).trans ?_
  rw [sum_add_distrib,visits_mass,visits_mass]; linarith

theorem visits_mix (u : Fin n) (l : ℕ) (z : Vec n) :
    ∑ v, visits u l v * z v = ∑ t ∈ range l, z (site u t) := by
  simp only [visits,sum_mul]
  rw [sum_comm]
  simp [point,ite_mul]

theorem sibling_mix (u : Fin n) (hl : 0 < l) (z : Vec n) :
    mix (sibling u l) z = (avg u l z - avg (site u l) l z)/2 := by
  simp only [mix,sibling,div_mul_eq_mul_div,sum_quot,sub_mul,sum_sub_distrib,visits_mix,avg]
  field_simp

theorem avg_split (u : Fin n) (hl : 0 < l) (z : Vec n) :
    avg u (2*l) z = (avg u l z + avg (site u l) l z)/2 := by
  simp only [avg,two_mul,sum_range_add,site_add,Nat.cast_add]
  rw [← two_mul (l:ℝ)]
  field_simp

theorem visits_diff (u : Fin n) (l : ℕ) (v : Fin n) :
    visits u l v - visits u l (v+1) = point (site u l) (v+1) - point u (v+1) := by
  have he (t : ℕ) : point (site u t) v = point (site u (t+1)) (v+1) := by
    simp [point,site_succ]
  unfold visits
  rw [show (∑ t ∈ range l, point (site u t) v) =
    ∑ t ∈ range l, point (site u (t+1)) (v+1) from sum_congr rfl (fun t _ => he t)]
  have hf := sum_range_succ' (fun t => point (site u t) (v+1)) l
  rw [sum_range_succ,site_zero] at hf
  linarith only [hf]

theorem visits_tv (u : Fin n) (l : ℕ) : TV (visits u l) ≤ 2 := by
  have he (v : Fin n) : |visits u l v-visits u l (v+1)| ≤
      point (site u l) (v+1) + point u (v+1) := by
    rw [visits_diff]
    exact abs_sub_le_iff.mpr (by constructor <;>
      linarith only [point_nonneg (site u l) (v+1),point_nonneg u (v+1)])
  have hh (w : Fin n) : ∑ v, point w (v+1) = 1 :=
    (Equiv.sum_comp (Equiv.addRight 1) (point w)).trans (by simp [point])
  refine (sum_le_sum fun v _ => he v).trans ?_
  rw [sum_add_distrib,hh,hh]; norm_num

theorem sibling_tv (u : Fin n) (hl : 0 < l) : TV (sibling u l) ≤ 2/(l:ℝ) := by
  have he (v : Fin n) : |sibling u l v-sibling u l (v+1)| ≤
      (|visits u l v-visits u l (v+1)| +
        |visits (site u l) l v-visits (site u l) l (v+1)|)/(2*l) := by
    rw [sibling,sibling,← sub_div,abs_div,abs_of_pos (show 0 < 2*(l:ℝ) by positivity),
      sub_sub_sub_comm]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
  have hh := sum_le_sum (s := univ) fun v _ => he v
  rw [sum_quot,sum_add_distrib] at hh
  refine hh.trans ?_
  change (TV (visits u l)+TV (visits (site u l) l))/(2*l) ≤ _
  field_simp
  linarith only [visits_tv u l,visits_tv (site u l) l]

end
end RingGap.Sharp
