import SlopeMaximum

namespace RingGap.Sharp
noncomputable section
open Finset Fit
variable {n J j M m : ℕ} [NeZero n] {L A : ℝ} {E : Avg (State n)}

theorem walk_slope {z : Vec n} (hs : ∀ i, |z i - z (i+1)| ≤ L)
    (u : Fin n) (l : ℕ) : |z u - z (site u l)| ≤ l*L := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [site_succ,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (z (site u l)) _).trans (add_le_add ih (hs _))

theorem sibling_slope {z : Vec n} (hs : ∀ i, |z i - z (i+1)| ≤ L)
    (u : Fin n) {l : ℕ} (hl : 0 < l) : |mix (sibling u l) z| ≤ l*L := by
  have he (i : ℕ) : |z (site u i)-z (site (site u l) i)| ≤ l*L := by
    rw [← site_add,add_comm l i,site_add]
    exact walk_slope hs _ _
  have h := (abs_sum_le_sum_abs (fun i => z (site u i)-z (site (site u l) i))
    (range l)).trans (sum_le_sum fun i _ => he i)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  rw [sibling_mix u hl,avg,avg,← sub_div,abs_div,abs_div,
    abs_of_pos (show 0 < (l:ℝ) by positivity),abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ht := (div_le_iff₀' (show 0 < (l:ℝ) by positivity)).mpr h
  exact (div_le_self (by positivity) (by norm_num)).trans ht

theorem noise_slope (m : ℕ) (x y : State n) (i : Fin n) :
    |noiseVec m (x,y) i - noiseVec m (x,y) (i+1)| ≤ steep y + chain m x steep := by
  have hh := abs_le.mp (steep_covers y i)
  have hu := (chain m x).mono fun w => (abs_le.mp (steep_covers w i)).2
  have hl := (chain m x).mono fun w => (abs_le.mp (steep_covers w i)).1
  unfold slope at hu hl
  rw [Avg.sub] at hu hl
  simp_rw [← neg_one_mul (steep _),Avg.scale] at hl
  unfold slope at hh
  simp only [noiseVec,dev]
  exact abs_le.mpr (by constructor <;> linarith only [hh.1,hh.2,hu,hl])

theorem fine_level (J j m : ℕ) (q : PairState n) :
    level J j (noiseVec m q)^2 ≤
      2*(child J j:ℝ)^2 * (steep q.2^2 + chain m q.1 (fun y => steep y ^ 2)) := by
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i => |mix (family n J j i) (noiseVec m q)|)
  rw [level,high,he]
  have ht := sibling_slope (noise_slope m q.1 q.2)
    (site 0 (i.val*lengthAt J j)) (child_pos J j)
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
  rw [mul_pow, mul_assoc 2, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [(chain m q.1).sq steep,sq_nonneg (steep q.2 - chain m q.1 steep)]

def error (E : Avg (State n)) (m J j : ℕ) :=
  endpoints E m (fun q => level J j (noiseVec m q)^2)

theorem fine_mean (hj : j < J) (hl : (child J j:ℝ) ≤ ((j:ℝ)+1)^4)
    (hs : ((J:ℝ)+1)^12 * after E m (fun x => steep x^2) ≤ A*n) :
    ((j:ℝ)+1)^4 * error E m J j ≤ 4*A*n := by
  have he := (endpoints E m).mono (fine_level J j m)
  rw [Avg.scale,Avg.add] at he
  let S := after E m (fun x => steep x^2)
  have hu : endpoints E m (fun q => chain m q.1 (fun x => steep x^2)) = S :=
    E.eq fun x => (chain m x).const (chain m x (fun y => steep y^2))
  rw [hu] at he
  change error E m J j ≤ 2*(child J j:ℝ)^2 * (S+S) at he
  have hw : ((j:ℝ)+1)^4*(child J j:ℝ)^2 ≤ ((J:ℝ)+1)^12 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
      (by positivity : 0 ≤ ((j:ℝ)+1)^4)).trans ?_
    rw [← pow_mul,← pow_add,show 4+4*2 = 12 from rfl]
    gcongr
  have hp : 0 ≤ S := Avg.ge _ fun _ => sq_nonneg _
  unfold S at he hp
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((j:ℝ)+1)^4 by positivity),
    mul_le_mul_of_nonneg_right hw hp,hs]

end
end RingGap.Sharp
