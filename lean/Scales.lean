import WeakStationary

namespace RingGap.Fit
noncomputable section
open Finset Real
set_option exponentiation.threshold 900
variable {n R : ℕ} [NeZero n] {a t M : ℝ}

/-- One fixed choice of t covers all thresholds in a doubling argument. -/
def bottom (t : ℝ) := 10^140*t^21
def top (t : ℝ) := 10^140*t^23
def eps : ℝ := 1/10^40
def bonus : ℝ := 1/10^49
def jump : ℝ := 2^36
def price (M : ℝ) := 10^700 * (2+2*log M)

structure Window (n R : ℕ) (t M : ℝ) : Prop where
  ring : 3 ≤ n
  room : 7*R < n
  length : 0 < R
  space : 7*(R:ℝ) ≤ t
  one : 1 ≤ t
  lo : bottom t ≤ M
  hi : M ≤ top t

omit [NeZero n] in
theorem Window.mass (h : Window n R t M) : 10^140 * t^20 * t ≤ M := by
  rw [mul_assoc,← pow_succ]
  exact h.lo

omit [NeZero n] in
theorem Window.large (h : Window n R t M) : 1 ≤ M := by
  have he := one_le_pow₀ (n := 21) h.one
  have hl := h.lo
  unfold bottom at hl
  linarith only [he,hl]

omit [NeZero n] in
theorem Window.unit (h : Window n R t M) : 1 ≤ (R:ℝ) := by exact_mod_cast h.length

omit [NeZero n] in
theorem Window.parameters (h : Window n R t M) :
    ∃ a : ℝ, 10^8*(R*a) = M ∧ Regime n R a ∧ 4 ≤ eps*a ∧ Valley.level t ≤ a := by
  have hp : 0 < (R:ℝ) := by linarith only [h.unit]
  let a := M/(10^8*R)
  have he : 10^8*(R*a) = M := by unfold a; field_simp
  have ha : 10^100*t^20 ≤ a := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [he,h.mass,mul_le_mul_of_nonneg_left h.space (pow_nonneg
      (show 0 ≤ t by linarith only [h.one]) 20),mul_nonneg hp.le (pow_nonneg (zero_le_one.trans h.one) 20)]
  have hu := one_le_pow₀ (n := 20) h.one
  refine ⟨a,he,⟨h.ring,h.room,h.length,by linarith only [hu,ha]⟩,?_,?_⟩
  · unfold eps
    linarith only [hu,ha]
  · unfold Valley.level
    norm_num
    linarith only [hu,ha]

omit [NeZero n] in
theorem Window.rare (h : Window n R t M) (he : 10^8*(R*a) = M) :
    M^2 * (900*eps*a*errorRate R t) ≤ 10^650/t^2 := by
  have ht : 0 < t := by linarith only [h.one]
  have hm : 0 < M := by linarith only [h.large]
  have hr : 0 < (R:ℝ) := by linarith only [h.unit]
  have hh := mul_le_mul (pow_le_pow_left₀ hm.le h.hi 3) h.space (by positivity)
    (by unfold top; positivity)
  rw [top,mul_pow,← pow_mul t] at hh
  have hpow : t^(23*3)*t = t^70 := (pow_succ t 69).symm
  rw [mul_assoc ((10^140:ℝ)^3),hpow] at hh
  unfold eps errorRate Valley.coefficient
  field_simp
  linarith only [hh,congrArg (fun z => z*M^2*R) he,show 0 < t^70 by positivity]

end
end RingGap.Fit
