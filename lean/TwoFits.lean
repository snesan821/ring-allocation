import ActiveCuts
import Coherence

/-! The inner interval has five blocks, the outer interval seven.
Both have the same allowed slope a. The block scale is R*a. -/
namespace RingGap.Fit
noncomputable section
open Finset Real
open scoped Fin.NatCast
variable {n R : ℕ} [NeZero n] {a : ℝ} {x : State n} {i : Fin n}

structure Regime (n R : ℕ) (a : ℝ) : Prop where
  ring : 3 ≤ n
  room : 7*R < n
  length : 0 < R
  steep : 2 ≤ a

omit [NeZero n] in
theorem Regime.pos (h : Regime n R a) : 0 < a := lt_of_lt_of_le (by norm_num) h.steep
omit [NeZero n] in
theorem Regime.one (h : Regime n R a) : 1 ≤ (R:ℝ) := by exact_mod_cast h.length

def inner (i : Fin n) (R : ℕ) := segment (site i R) (5*R)
def outer (i : Fin n) (R : ℕ) := segment i (7*R)
def size (R : ℕ) (a : ℝ) := √R * (R*a)
def sensor (h : Regime n R a) (i : Fin n) := cut h.ring (inner i R) h.pos (10^6*size R a)

omit [NeZero n] in
theorem Regime.big (h : Regime n R a) : 2 ≤ size R a := by
  have ht : 1 ≤ √R := by simpa using sqrt_le_sqrt h.one
  exact h.steep.trans ((le_mul_of_one_le_left h.pos.le h.one).trans
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h.pos.le) ht))

omit [NeZero n] in
theorem Regime.bigger (h : Regime n R a) : 2 ≤ 10^6*size R a := by linarith only [h.big]

theorem spread_sign (h : Regime n R a) (ok : ¬Valley.opposite i (7*R) a x)
    {u m : ℕ} (hu : u+m ≤ 7*R) (hm : m ≤ 5*R)
    (hv : 10^5*(R*a) ≤ down (site i u) m x) :
    ∀ k < 7*R, -a ≤ slope (site i k) x := by
  intro k hk
  by_contra! he
  have low (j) (hj : j ∈ range m) : max (slope (site (site i u) j) x) 0 ≤ a := by
    rw [← site_add]
    refine max_le (le_of_not_gt fun hl => ok ⟨⟨u+j,by have := mem_range.mp hj; omega,hl⟩,
      k,hk,he⟩) h.pos.le
  have hs := sum_le_sum low
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have hh : (m:ℝ) ≤ 5*R := by exact_mod_cast hm
  unfold down at hv
  linarith only [hv,hs,mul_le_mul_of_nonneg_right hh h.pos.le,
    mul_pos (show 0 < (R:ℝ) by linarith only [h.one]) h.pos]

theorem detect (h : Regime n R a) (ok : ¬Valley.opposite i (7*R) a x)
    (hv : 5*10^7*(R*a) ≤ down (site i (3*R)) R x) : sensor h i x = 1 := by
  have hp : 0 < (R:ℝ)*a := mul_pos (by linarith only [h.one]) h.pos
  have hs := spread_sign h ok (u := 3*R) (m := R) (by omega) (by omega) (by linarith)
  have hl (k) (hk : k < 5*R) : -a ≤ slope (site (site i R) k) x := by
    rw [← site_add]; exact hs _ (by omega)
  obtain ⟨w,hw⟩ := exists_certificate h.ring (inner i R) h.pos x
  have hd : 5*10^7*(R*a) ≤ down (site (site i R) (2*R)) R x := by
    rwa [← site_add,show R+2*R = 3*R by omega]
  have hr := (all_active h.ring hw h.pos h.pos.le hl (K := 5*10^7*(R*a))
    (by push_cast; linarith only [hp]) (by positivity) h.length (by omega)
    (by have := h.room; omega) (by omega) (by omega) hd).1
  apply cut_full h.ring h.pos h.bigger
  unfold size inner at *
  linarith only [hr,mul_nonneg (sqrt_nonneg (R:ℝ)) hp.le]

theorem activation (h : Regime n R a) (ok : ¬Valley.opposite i (7*R) a x)
    (hu : 0 < sensor h i x) {w : Field n} (hw : Certificate (outer i R) a x w) :
    2*size R a ≤ radius h.ring (outer i R) h.pos x ∧ ∀ c < 7*R, 0 < w (site i c) := by
  have hp : 0 < (R:ℝ)*a := mul_pos (by linarith only [h.one]) h.pos
  have hd : 10^5*(R*a) ≤ down (site i R) (5*R) x := by
    have ht := (cut_unit h.ring (inner i R) h.pos h.bigger x).2.1
    have hv : 10^6*size R a/2 ≤ radius h.ring (inner i R) h.pos x := by
      by_contra! he
      rw [band,ite_eq_right he.not_ge] at ht
      exact hu.not_ge ht
    have h1 : √((5*R:ℕ):ℝ) ≤ 3*√R := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      linarith only [h.one]
    have h2 := (hv.trans (radius_upper h.ring h.pos (by have := h.room; omega) _)).trans
      (mul_le_mul_of_nonneg_right h1 (down_pos _ _ _))
    have hr : 0 < √R := sqrt_pos.mpr (by linarith only [h.one])
    apply le_of_mul_le_mul_left _ hr
    unfold size at h2
    linarith only [h2,mul_pos hr hp]
  have hs := spread_sign h ok (by omega) (by omega) hd
  obtain ⟨hu',hv⟩ := all_active h.ring hw h.pos h.pos.le hs (K := 10^5*(R*a))
    (by push_cast; linarith only [hp]) (by positivity) h.length (by omega)
    h.room (by omega) (by omega) hd
  refine ⟨?_,hv⟩
  unfold size outer at *
  linarith only [hu',mul_nonneg (sqrt_nonneg (R:ℝ)) hp.le]

end
end RingGap.Fit
