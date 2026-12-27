import ArcDrift
import Overshoot

namespace RingGap.Valley
noncomputable section
open Finset
open scoped Fin.NatCast
variable {n : ℕ} [NeZero n]

def depth (i : Fin n) (d : ℕ) (b : Bool) (x : State n) :=
  min (tilt (i,b) x) (tilt (i+(d:Fin n),!b) x)

def pairEvent (i : Fin n) (d : ℕ) (b : Bool) (K : ℝ) (x : State n) :=
  if K < depth i d b x then (1:ℝ) else 0

/-- A concave minimum permits an upper tangent even at a tie.
No truncation at the lower end of the area is needed. -/
def score (i : Fin n) (d : ℕ) (b : Bool) (K c : ℝ) (x : State n) :=
  depth i d b x + min (c * area i d b x) K

def potential (i : Fin n) (d : ℕ) (b : Bool) (K c : ℝ) (x : State n) :=
  plus (2*K) (score i d b K c x) ^ 2

theorem active (i : Fin n) (d : ℕ) (b : Bool) (x : State n) :
    ∃ j : Mark n, depth i d b x = tilt j x ∧ ∀ y, depth i d b y ≤ tilt j y := by
  rcases min_choice (tilt (i,b) x) (tilt (i+(d:Fin n),!b) x) with h|h
  · exact ⟨(i,b),h,fun _ => min_le_left _ _⟩
  · exact ⟨(i+(d:Fin n),!b),h,fun _ => min_le_right _ _⟩

theorem tangent (i : Fin n) (d : ℕ) (b : Bool) (x : State n) (K c : ℝ) :
    ∃ r : ℝ, (r = c ∨ (r = 0 ∧ K ≤ c * area i d b x)) ∧ ∀ y,
      min (c * area i d b y) K - min (c * area i d b x) K ≤
        r * (area i d b y - area i d b x) := by
  rcases le_total (c * area i d b x) K with h|h
  · refine ⟨c,.inl rfl,fun y => ?_⟩
    rw [min_eq_left h,mul_sub]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · refine ⟨0,.inr ⟨rfl,h⟩,fun y => ?_⟩
    rw [min_eq_right h,zero_mul]
    exact sub_nonpos.mpr (min_le_right _ _)

theorem penalty {K c h r z : ℝ} (hk : 0 < K) (hc : 0 ≤ c)
    (hr : r = c ∨ (r = 0 ∧ K ≤ c*h)) :
    c*K * (if 4*K < z then (1:ℝ) else 0) ≤
      2 * plus (2*K) (z + min (c*h) K) * r +
      c*K * (if K ≤ |c*h| then (1:ℝ) else 0) := by
  have hp := plus_pos (2*K) (z + min (c*h) K)
  have hr' : 0 ≤ r := by rcases hr with h|⟨h,_⟩ <;> rw [h]; exact hc
  split
  · split
    · linarith only [mul_nonneg hp hr']
    next hw =>
      have hw' := abs_lt.mp (lt_of_not_ge hw)
      have he : r = c := hr.resolve_right (fun h => hw'.2.not_ge h.2)
      rw [he,min_eq_left hw'.2.le]
      have hl := le_max_left (z + c*h - 2*K) 0
      unfold plus
      have hg : K ≤ max (z + c*h - 2*K) 0 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hg hc,mul_nonneg hk.le hc]
  · rw [mul_zero]
    split <;> positivity

theorem score_step (i : Fin n) (d : ℕ) (b : Bool) (x : State n) (K c : ℝ)
    {j : Mark n} (hj : depth i d b x = tilt j x) (hj' : ∀ y, depth i d b y ≤ tilt j y)
    {r : ℝ} (hr : ∀ y, min (c * area i d b y) K - min (c * area i d b x) K ≤
      r * (area i d b y - area i d b x)) (y : State n) :
    potential i d b K c y ≤ potential i d b K c x +
      2 * plus (2*K) (score i d b K c x) *
        ((tilt j y - tilt j x) + r * (area i d b y - area i d b x)) +
      2 * (tilt j y - tilt j x)^2 + 2*r^2 * (area i d b y - area i d b x)^2 := by
  let z := score i d b K c x
  let a := tilt j y - tilt j x
  let u := r * (area i d b y - area i d b x)
  have ht : score i d b K c y ≤ z + (a+u) := by
    unfold z a u score
    linarith only [hj,hj' y,hr y]
  have hs := pow_le_pow_left₀ (plus_pos (2*K) (score i d b K c y))
    (show plus (2*K) (score i d b K c y) ≤ plus (2*K) (z + (a+u)) from
      max_le_max (sub_le_sub ht le_rfl) le_rfl) 2
  have hp := plus_step (2*K) z (z + (a+u))
  rw [add_sub_cancel_left] at hp
  unfold potential
  dsimp only [z,a,u] at *
  linarith only [hp,hs,sq_nonneg ((tilt j y - tilt j x) - r*(area i d b y - area i d b x))]

end
end RingGap.Valley
