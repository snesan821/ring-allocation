import BlockSymmetry

namespace RingGap.Fit
noncomputable section
open Finset
open scoped Fin.NatCast
variable {n R H : ℕ} [NeZero n] [NeZero H] {a e : ℝ}

def lonely (i j : Fin n) (R : ℕ) (a e : ℝ) (x : State n) : ℝ :=
  if 5*10^7*(R*a) ≤ down i R x ∧ vol j R x < R*(e*a)/2 then 1 else 0

def isolated (R : ℕ) (a e : ℝ) (x : State n) : ℝ :=
  if 10^8*(R*a) ≤ vol 0 R x ∧ vol (site 0 R) R x < R*(e*a)/2 then 1 else 0

theorem many_low (i : Fin n) (x : State n) {b : ℝ} (hb : 0 < b)
    (h : vol i R x < R*b/2) : (R:ℝ)/2 ≤ lowCount i R b x := by
  have each (k) : b ≤ |slope (site i k) x| + b*low b (site i k) x := by
    unfold low
    split <;> linarith [abs_nonneg (slope (site i k) x),le_abs_self (slope (site i k) x)]
  have hs := sum_le_sum (s := range R) fun k _ => each k
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hs
  apply le_of_mul_le_mul_left _ hb
  unfold vol at h
  unfold lowCount
  linarith only [h,hs]

theorem one_side (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (i : Fin n) (u : ℕ) (hl : 0 < u) (hr : u+R < 7*R) :
    start H n (lonely (site i (3*R)) (site i u) R a e) ≤
      28000*e*start H n (heavy 0 R (R*a/64)) +
      225*e*a*start H n (exception i R a) := by
  have each (x : State n) :
      R/2 * lonely (site i (3*R)) (site i u) R a e x ≤
      sensor h i x * lowCount (site i u) R (e*a) x + (R:ℝ)/2*exception i R a x := by
    have hp : 0 ≤ lowCount (site i u) R (e*a) x :=
      sum_nonneg fun _ _ => by unfold low; split <;> norm_num
    have hn := (sensor_unit h i x).1
    unfold lonely exception Valley.bad
    split
    next hv =>
      split
      · linarith only [mul_nonneg hn hp]
      next ok =>
        rw [detect h ok hv.1]
        linarith only [many_low _ _ (by linarith : 0 < e*a) hv.2]
    · split <;> rw [mul_zero] <;> positivity
  have ht := (start H n).mono each
  rw [Avg.scale,Avg.add,Avg.scale] at ht
  have hc := low_block (H := H) h he he' hb i u hl hr
  have hw := mul_le_mul_of_nonneg_left (wide_cost (H := H) i R a)
    (show 0 ≤ 2000*(R:ℝ)*e by positivity)
  have hp : 0 ≤ start H n (exception i R a) := Avg.ge _ (Valley.bad_test _ _ _).pos
  have hR : 0 < (R:ℝ) := by linarith only [h.one]
  apply le_of_mul_le_mul_left _ hR
  linarith only [ht,hc,hw,mul_le_mul_of_nonneg_right hb (mul_nonneg hR.le hp),
    mul_nonneg hR.le hp]

theorem reflect_isolated (i : Fin n) (R : ℕ) (a e : ℝ) (x : State n)
    (hi : site i (3*R) = 0) :
    isolated R a e x ≤ lonely 0 (site i (4*R)) R a e x +
      lonely 0 (site i (2*R)) R a e (mirror (0+site 0 R) x) := by
  have hj : site i (4*R) = site 0 R := by
    rw [show 4*R = 3*R+R by omega,site_add,hi]
  have hk : site i (2*R) = 0-(R:Fin n) := by
    rw [eq_sub_iff_add_eq]
    rw [show 3*R = 2*R+R by omega,site_add] at hi
    exact hi
  unfold isolated lonely
  rw [hj,hk,flipped_next]
  have hd := reflected (0 : Fin n) R x
  split_ifs <;> first | norm_num1; done | push Not at *; grind

theorem spreading (h : Regime n R a) (he : 0 < e) (he' : e ≤ 1) (hb : 4 ≤ e*a)
    (i : Fin n) (hi : site i (3*R) = 0) :
    start H n (isolated R a e) ≤
      56000*e*start H n (heavy 0 R (R*a/64)) +
      450*e*a*start H n (exception i R a) := by
  have hp := h.length
  have hl := one_side (H := H) h he he' hb i (2*R) (by omega) (by omega)
  have hr := one_side (H := H) h he he' hb i (4*R) (by omega) (by omega)
  rw [hi] at hl hr
  have ht := (start H n).mono fun x => reflect_isolated i R a e x hi
  rw [Avg.add,start_mirror _ (lonely 0 (site i (2*R)) R a e)] at ht
  linarith only [hl,hr,ht]

end
end RingGap.Fit
