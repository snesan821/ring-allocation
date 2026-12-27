import Ends

/-! Weights z are in [0,1]. Carry their sum until the next crossing, stopping
new charges when the age reaches b. Subtracting 64 times the square of
this sum from the potential pays for all crossings by completing squares. -/
namespace RingGap
noncomputable section

def carry (h : Prop) [Decidable h] (a w z b : ℝ) :=
  if h then 0 else if a < b then w + z else w

def older (h : Prop) [Decidable h] (a : ℝ) := if h then 0 else a + 1

def pot (L w d : ℝ) := L*w*d - 64*w^2

theorem carry_bounds (h : Prop) [Decidable h] {a w z b : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hwa : w ≤ a) (hwb : w ≤ b+1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 < b) :
    0 ≤ older h a ∧ 0 ≤ carry h a w z b ∧ carry h a w z b ≤ older h a ∧
      carry h a w z b ≤ b+1 := by
  unfold older carry
  split_ifs <;> constructor <;> first | linarith | exact ⟨by linarith,by linarith,by linarith⟩

theorem pay (L w d : ℝ) : pot L w d ≤ L^2/256 * d^2 := by
  unfold pot
  linarith only [sq_nonneg (L*d - 128*w)]

theorem charge (h : Prop) [Decidable h] {L b a w z d e q c : ℝ}
    (hL : 0 ≤ L) (hb : 0 < b) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hwa : w ≤ a) (hwb : w ≤ b+1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hq : 0 ≤ q)
    (yes : h → d^2 ≤ q) (no : ¬h → d ≤ e + c) :
    L*z*d + pot L w d ≤ pot L (carry h a w z b) e +
      (L*(b+1)*c + L^2/256*q) + (64*(2*a+1)*z + L/b*a*d) := by
  have h0 := mul_nonneg (mul_nonneg (div_nonneg hL hb.le) ha) hd
  have h1 : 0 ≤ 64*(2*a+1)*z := by positivity
  have h2 : 0 ≤ L*(b+1)*c := by positivity
  have h3 : 0 ≤ L^2/256*q := by positivity
  have h4 : 64 * ((w+z)^2 - w^2) ≤ 64*(2*a+1)*z := by
    linarith only [mul_le_mul_of_nonneg_right hwa hz, mul_le_mul_of_nonneg_left hz' hz]
  have over (h' : ¬a < b) : L*z*d ≤ L/b*a*d := by
    apply mul_le_mul_of_nonneg_right _ hd
    calc
      _ ≤ L := by simpa using mul_le_mul_of_nonneg_left hz' hL
      _ = L/b*b := (div_mul_cancel₀ L hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h') (div_nonneg hL hb.le)
  unfold carry
  split
  next hy =>
    have h5 := mul_le_mul_of_nonneg_left (yes hy) (show 0 ≤ L^2/256 by positivity)
    have h6 := pay L (w+z) d
    unfold pot at *
    linarith only [h0,h2,h4,h5,h6]
  next hn =>
    have h5 := mul_le_mul_of_nonneg_left (no hn) (mul_nonneg hL hw)
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwb hL) hc
    unfold pot
    split
    next =>
      have h7 := mul_le_mul_of_nonneg_left (no hn) (mul_nonneg hL hz)
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show w+z ≤ b+1 by linarith) hL) hc
      linarith only [h0,h3,h4,h5,h7,h8]
    next hx => linarith only [h1,h3,h5,h6,over hx]

end
end RingGap
