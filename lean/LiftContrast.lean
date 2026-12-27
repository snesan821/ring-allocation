import Jumps

namespace RingGap.Lift
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def TV (w : Fin n → ℝ) := ∑ i, |w i - w (i+1)|

theorem signed (x : State n) (w : Fin n → ℝ) (hw : ∑ i, w i = 0) :
    |∑ b, w (pick x b)| ≤ TV w := by
  let e := fun i => (∑ t : Bool, w (pick x (i,t))) - (w i+w (i+1))
  have h (i : Fin n) : |e i| ≤ |w i-w (i+1)| := by
    unfold e
    rw [Fintype.sum_bool]
    rcases lt_trichotomy (x i) (x (i+1)) with h|h|h
    · simp only [pick,h,true_or,↓reduceIte]
      exact le_of_eq (congrArg abs (by ring))
    · simp [pick,h,add_comm,abs_nonneg]
    · simp [pick,not_lt.mpr h.le,h.ne']
      rw [← abs_neg (w i-w (i+1))]
      exact le_of_eq (congrArg abs (by ring))
  have hs : ∑ i, w (i+1) = 0 := (Equiv.sum_comp (Equiv.addRight 1) w).trans hw
  have he : (∑ i, e i) = ∑ b, w (pick x b) := by
    rw [Fintype.sum_prod_type]
    simp only [e,sum_sub_distrib,sum_add_distrib,hs,hw,add_zero,sub_zero]
  rw [← he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

theorem unsigned (hn : 3 ≤ n) (x : State n) (w : Fin n → ℝ) :
    ∑ b, |w (pick x b)| ≤ 4 * ∑ i, |w i| := by
  rw [← fiber_sum (pick x),mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ = ∑ _b ∈ cell (pick x) i, |w i| :=
      sum_congr rfl fun b hb => by rw [(mem_cell _).mp hb]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (four_marks hn x i) (abs_nonneg _)

def col (xs : List (State n)) (j i : Mark n) :=
  pass xs (delta i) j - flat n

def contrast (w : Fin n → ℝ) (t : History n) (i : Mark n) :=
  ∑ j, w (pick t.2 j) * col t.1 j i

theorem center (w : Fin n → ℝ) (t : History n) (i : Mark n) :
    (∑ v, w v * centered v t i) = contrast w t i := by
  unfold contrast
  rw [← fiber_sum (pick t.2)]
  apply sum_congr rfl
  intro v _
  rw [centered,mul_sum]
  exact sum_congr rfl fun j hj => by rw [(mem_cell _).mp hj]; rfl

theorem square {I : Type} [Fintype I] (z : I → ℝ) (B : I → I → ℝ) (a : I)
    {D : ℝ} (hd : ∀ j, z j ≠ 0 → ∑ i, (B j i - B a i)^2 ≤ D) :
    ∑ i, (∑ j, z j * B j i)^2 ≤
      2*(∑ j, |z j|)^2*D + 2*(∑ j, z j)^2*(∑ i, B a i ^ 2) := by
  let L := ∑ j, |z j|
  have hl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have point (i : I) :
      (∑ j, z j * B j i)^2 ≤
        2*L*(∑ j, |z j| *(B j i - B a i)^2) + 2*(∑ j, z j)^2*B a i ^ 2 := by
    have ht := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset I)
      (r := fun j => z j * (B j i - B a i)) (f := fun j => |z j|)
      (g := fun j => |z j| * (B j i - B a i)^2) (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) (fun j _ => by rw [← mul_assoc,← sq,sq_abs,mul_pow])
    change _ ≤ L * _ at ht
    rw [show (∑ j, z j * B j i) = (∑ j, z j * (B j i - B a i)) +
        (∑ j, z j)*B a i by simp [mul_sub,sum_sub_distrib,sum_mul]]
    linarith only [ht,sq_nonneg ((∑ j, z j * (B j i - B a i)) - (∑ j, z j)*B a i)]
  have h := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s := univ) (t := univ)
    (f := fun i j => |z j| *(B j i-B a i)^2)] at h
  have hb : (∑ j, ∑ i, |z j| * (B j i - B a i)^2) ≤ L*D := by
    unfold L
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hj : z j = 0
    · simp [hj]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hd j hj) (abs_nonneg _)
  change _ ≤ 2*L^2*D + _
  linarith only [h,mul_le_mul_of_nonneg_left hb hl]

theorem jump_bound (hn : 3 ≤ n) (k : ℕ) (x : State n) (w : Fin n → ℝ)
    (hw : ∑ i, w i = 0) (hw' : ∑ i, |w i| ≤ 2)
    (D M : History n → ℝ) (hd : ∀ t, 0 ≤ D t)
    (hc : ∀ t : History n, ∃ a, (∑ i, col t.1 a i ^ 2) ≤ M t ∧
      ∀ j, w (pick t.2 j) ≠ 0 → ∑ i, (col t.1 j i - col t.1 a i)^2 ≤ D t) :
    jobs n (fun i => (∑ v, w v * jump k x v i)^2) ≤
      history k x (fun t => 128*D t + 2*(TV w)^2*M t)/(2*n : ℝ) := by
  have he (i : Mark n) :
      (∑ v, w v * jump k x v i) = history k x (fun t => contrast w t i) := by
    simp only [← center,Avg.sum,Avg.scale,jump_center]
  have h : (∑ i, (∑ v, w v * jump k x v i)^2) ≤
      history k x (fun t => ∑ i, contrast w t i ^ 2) := by
    rw [Avg.sum]
    exact sum_le_sum fun i _ => by rw [he]; exact Avg.sq _ _
  rw [jobs_sum]
  refine div_le_div_of_nonneg_right (h.trans ?_) (by positivity)
  apply Avg.mono
  intro t
  obtain ⟨a,ha,hq⟩ := hc t
  let z := fun j => w (pick t.2 j)
  apply (square z (col t.1) a hq).trans
  apply add_le_add
  · have hz : (∑ i, |z i|) ≤ 8 := by linarith only [unsigned hn t.2 w,hw']
    have hs := pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) hz 2
    exact mul_le_mul_of_nonneg_right (by linarith) (hd t)
  · apply mul_le_mul _ ha (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (signed t.2 w hw) 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left hs (by norm_num)

end
end RingGap.Lift
