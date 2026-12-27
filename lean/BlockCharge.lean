import SensorPair

namespace RingGap.Fit
noncomputable section
open Finset
variable {n H m R : ℕ} [NeZero n] [NeZero H] {a e : ℝ}

theorem full_cost (h : Regime n R a) (i : Fin n) :
    start H n (heavy 0 R (10^8*(R*a))) ≤
      2*(start H n (full h i) + start H n (exception i R a)) := by
  let j := site i (3*R)
  let A := fun x => if 5*10^7*(R*a) ≤ down j R x then (1:ℝ) else 0
  have h1 (x) : heavy j R (10^8*(R*a)) x ≤ A x + A (mirror (j+site j R) x) := by
    unfold heavy A
    have hh := reflected j R x
    split_ifs <;> linarith
  have h2 (x) : A x ≤ full h i x + exception i R a x := by
    have h0 := (full_unit h i x).1
    have h3 : 0 ≤ exception i R a x := (Valley.bad_test _ _ _).pos _
    unfold A
    split
    next hv =>
      unfold exception Valley.bad
      split
      · linarith only [h0]
      next ok => rw [full,ite_eq_left (detect h ok hv),add_zero]
    exact add_nonneg h0 h3
  have ht := (start H n).mono h1
  have hu := (start H n).mono h2
  rw [heavy_at,Avg.add,start_mirror _ A] at ht
  rw [Avg.add] at hu
  linarith only [ht,hu]

def leak (h : Regime n R a) (i : Fin n) (k : ℕ) (x : State n) :=
  full h i x * (sensor h i x - slow k x (sensor h i))

theorem leak_cost (h : Regime n R a) (i : Fin n) (hm : m ≤ H)
    (k : ℕ) (hk : k ≤ m) (hK : (m:ℝ) ≤ e*n*(R*a)^2) :
    n*start H n (leak h i k) ≤ 280*n*e*start (H+m) n (heavy 0 R (R*a/64)) := by
  have ha := h.pos
  have hr : 0 < (R:ℝ) := by linarith only [h.one]
  have he : 0 ≤ e := by
    by_contra! hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    linarith only [hK,Nat.cast_nonneg (α := ℝ) m,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hn') (sq_pos_of_pos (mul_pos hr ha))]
  have ht := retain (full_unit h i) (fun x => (sensor_unit h i x).1)
    (flat_cut _ _ _ (by linarith only [h.bigger]))
    (fun x => mul_nonneg (by positivity : 0 ≤ 40/((R:ℝ)*a)^2) (heavy_unit i (7*R) (R*a/8) x).1)
    (sensor_drift h i) hm k hk
  rw [Avg.scale] at ht
  refine ht.trans ?_
  have hw := wide_cost (H := H+m) i R a
  have hp : 0 ≤ start (H+m) n (wide i R a) := Avg.ge _ fun _ => (heavy_unit _ _ _ _).1
  have hb : (k:ℝ)*(40/(R*a)^2) ≤ 40*e*n := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [show (k:ℝ) ≤ m by exact_mod_cast hk,hK]
  change k * (40/(R*a)^2 * start (H+m) n (wide i R a)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb hp,
    mul_le_mul_of_nonneg_left hw (mul_nonneg he (Nat.cast_nonneg n))]

theorem per_block (h : Regime n R a) (i : Fin n) (he : 0 < e) (he' : e ≤ 1)
    (hb : 4 ≤ e*a) (hm : m ≤ H) (k : ℕ) (hk : k ≤ m) (hK : (m:ℝ) ≤ e*n*(R*a)^2) :
    n*(e*a)/4 * start H n (full h i) ≤ coupled (start H n) k losses +
      n*(e*a)*(15000*e*start (H+m) n (heavy 0 R (R*a/64)) +
        112*e*a*start (H+m) n (exception i R a)) := by
  let b := e*a
  let L := fun x => sensor h i x * lowCount (site i (3*R)) R b x
  have hl (x) : 0 ≤ L x := mul_nonneg (sensor_unit h i x).1
    (sum_nonneg fun _ _ => by unfold low; split <;> norm_num)
  have ha := h.pos
  have hp := h.length
  have ht := sum_le_sum (s := range R) fun j _ =>
    mul_le_mul_of_nonneg_left (compare_mean (H := H) h i (site (site i (3*R)) j) hb k)
      (Nat.cast_nonneg (α := ℝ) n)
  have hs := sum_le_sum (s := range R) fun j _ =>
    loss_local (H := H) (site (site i (3*R)) j) k
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib] at ht hs
  rw [← Avg.sum (later (start H n) k)] at ht
  have hh := later_extend hl hk hm
  have hu := low_block (H := H+m) h he he' hb i (3*R) (by omega) (by omega)
  have hw := wide_cost (H := H+m) i R a
  have hr : 0 < (R:ℝ) := by exact_mod_cast hp
  have hv := leak_cost h i hm k hk hK
  have h0 : 0 ≤ start (H+m) n (heavy 0 R (R*a/64)) := Avg.ge _ fun _ => (heavy_unit _ _ _ _).1
  apply le_of_mul_le_mul_left _ hr
  unfold L b lowCount at hh
  unfold leak at hv
  unfold lowCount at hu
  simp only [← mul_sum] at ht
  linarith only [ht,hs,mul_le_mul_of_nonneg_left hh (show 0 ≤ n*(e*a) by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ n*(e*a) by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ n*(e*a)*R*e by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ R*(e*a) by positivity),
    mul_nonneg (show 0 ≤ n*(e*a)*R*e by positivity) h0]

end
end RingGap.Fit
