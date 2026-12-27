import ValleyDrift
import EdgeTail

namespace RingGap.Valley
noncomputable section
open Finset Real
open scoped Fin.NatCast
variable {n H : ℕ} [NeZero n] [NeZero H] {K t : ℝ}

theorem small_area (i : Fin n) (d : ℕ) (b : Bool) (x : State n) (hk : 0 ≤ K)
    (hs : ∀ k < d, |slope (i+(k:Fin n)) x| ≤ K) :
    |area i d b x| ≤ (d:ℝ)^2 * K := by
  have along (k : ℕ) (h : k ≤ d) : |load i x - load (i+(k:Fin n)) x| ≤ (k:ℝ)*K := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,Nat.cast_succ,← add_assoc i,add_mul,one_mul]
      exact (abs_sub_le _ (load (i+(k:Fin n)) x) _).trans (add_le_add
        (ih (by omega)) (hs k h))
  have each (k : ℕ) (h : k ∈ range d) :
      |load i x - load (i+(k:Fin n)+1) x| ≤ (d:ℝ)*K := by
    have h' : k+1 ≤ d := mem_range.mp h
    simpa only [Nat.cast_succ,← add_assoc i] using
      (along (k+1) h').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h') hk)
  rw [area,abs_mul,show |pol b| = 1 by cases b <;> simp [pol],one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]

def scale (t : ℝ) := 1/(2*t^19)

theorem scale_le (ht : 1 ≤ t) (d : ℕ) (hd : (d:ℝ) ≤ t) : scale t*d ≤ 1 := by
  have hp : 0 < t := by linarith
  have h : t ≤ t^19 := le_self_pow₀ ht (by decide)
  unfold scale
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem far_le (i : Fin n) (d : ℕ) (b : Bool) (x : State n)
    (ht : 1 ≤ t) (hd : (d:ℝ) ≤ t) (hk : t^20 ≤ K) :
    far i d b K (scale t) x ≤ ∑ k ∈ range d, large (t^37) (i+(k:Fin n)) x := by
  have hp : 0 < t := by linarith
  have hpos (k : ℕ) (_ : k ∈ range d) : 0 ≤ large (t^37) (i+(k:Fin n)) x := by
    unfold large; split <;> norm_num
  unfold far
  split
  next h =>
    by_contra! h'
    have hs (k : ℕ) (h : k < d) : |slope (i+(k:Fin n)) x| ≤ t^37 := by
      by_contra! he
      have hl := (single_le_sum hpos (mem_range.mpr h)).trans_lt h'
      rw [large,ite_eq_left he] at hl
      exact lt_irrefl _ hl
    have hb := (small_area i d b x (by positivity) hs).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) (by positivity))
    rw [abs_mul,abs_of_pos (show 0 < scale t by unfold scale; positivity)] at h
    have hh := (hk.trans h).trans (mul_le_mul_of_nonneg_left hb (by unfold scale; positivity))
    rw [scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
    linarith only [hh,show 0 < t^39 by positivity]
  exact sum_nonneg hpos

theorem far_cost (hn : 3 ≤ n) (i : Fin n) (d : ℕ) (b : Bool)
    (ht : 1 ≤ t) (hd : (d:ℝ) ≤ t) (hk : t^20 ≤ K)
    (h : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    t^72 * start H n (far i d b K (scale t)) ≤ 10^34 := by
  have hp : 0 < t := by linarith
  have hm := (start H n).mono fun x => far_le i d b x ht hd hk
  rw [Avg.sum] at hm
  have he := sum_le_sum (s := range d) fun k _ =>
    edge_probability hn (one_le_pow₀ ht) (i+(k:Fin n)) h
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at he
  have hl : edgeCost (t^37) ≤ 10^34*t := by
    rw [edgeCost,log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos hp,ht]
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  have hb := (mul_le_mul_of_nonneg_left hm (sq_nonneg (t^37))).trans
    (he.trans ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))))
  rw [← pow_mul,show 37*2 = 2+72 from rfl,pow_add, mul_assoc] at hb
  linarith only [hb]

end
end RingGap.Valley
