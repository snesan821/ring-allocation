import BlockBound

/-! Capping the excess before squaring lets us work at exponent two.
The parent cap doubles, so even a saturated child can still earn a gain. -/
namespace RingGap.Fit
noncomputable section
variable {K B x y : ℝ}

def cap (K B x : ℝ) := min (plus K x) B

def missed (K B x y : ℝ) := if y < bonus*min x B then cap K B x ^ 2 else 0

theorem cap_bounds (hk : 0 ≤ K) (hb : 0 ≤ B) (hx : 0 ≤ x) :
    0 ≤ cap K B x ∧ cap K B x ≤ min x B :=
  ⟨le_min (plus_pos _ _) hb,min_le_min (max_le (by linarith) hx) le_rfl⟩

theorem cap_zero (hb : 0 ≤ B) (hx : x ≤ K) : cap K B x = 0 := by
  rw [cap,plus,max_eq_right (sub_nonpos.mpr hx),min_eq_left hb]

theorem bonus_pos : 0 < bonus := by norm_num [bonus]

theorem parent_room (hk : 0 ≤ K) (hx : K ≤ x) :
    cap K B x + min y B ≤ cap (K/jump) (2*B) (x+y) := by
  have hj : K/jump ≤ K := div_le_self hk (by linarith only [jump_ge])
  have he : cap K B x ≤ x-K := by
    rw [cap,plus,max_eq_left (sub_nonneg.mpr hx)]
    exact min_le_left _ _
  exact le_min ((show cap K B x + min y B ≤ x+y-K/jump by
    linarith only [he,hj,min_le_left y B]).trans (le_max_left _ _)) (by
      linarith only [show cap K B x ≤ B from min_le_right _ _,min_le_right y B])

theorem cap_boost (hk : 0 ≤ K) (hb : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+bonus)*cap K B x^2 + cap K B y^2 ≤
      cap (K/jump) (2*B) (x+y)^2 + bonus*missed K B x y := by
  obtain ⟨px,bx⟩ := cap_bounds hk hb hx
  obtain ⟨py,by'⟩ := cap_bounds hk hb hy
  have hm : 0 ≤ missed K B x y := by unfold missed; split <;> positivity
  rcases le_total x K with h|h
  · rw [cap_zero hb h,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg bonus_pos.le hm))
    exact pow_le_pow_left₀ py (min_le_min
      (max_le_max (by linarith only [hx,div_le_self hk (by linarith only [jump_ge] : 1 ≤ jump)])
        le_rfl) (by linarith)) 2
  have hp := parent_room (B := B) (y := y) hk h
  have hz := pow_le_pow_left₀ (add_nonneg px (le_min hy hb)) hp 2
  have hh := pow_le_pow_left₀ py by' 2
  unfold missed
  split
  · linarith only [hz,hh,mul_nonneg px (le_min hy hb)]
  next hn =>
    have he : bonus*cap K B x ≤ min y B :=
      (mul_le_mul_of_nonneg_left bx bonus_pos.le).trans (le_min (le_of_not_gt hn)
        (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) bonus_pos.le)
          (mul_le_of_le_one_left hb (by norm_num [bonus]))))
    linarith only [hz,hh,mul_le_mul_of_nonneg_left he px,mul_nonneg px (le_min hy hb)]

def dyad (K : ℝ) (j : ℕ) := 2^j*K

theorem dyad_succ (K : ℝ) (j : ℕ) : dyad K (j+1) = 2*dyad K j := by
  rw [dyad,dyad,pow_succ',mul_assoc]

theorem dyad_mono (hk : 0 ≤ K) {j m : ℕ} (h : j ≤ m) :
    dyad K j ≤ dyad K m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hk

theorem dyad_lower (hk : 0 ≤ K) (j : ℕ) : K ≤ dyad K j := by
  simpa [dyad] using dyad_mono hk (Nat.zero_le j)

end
end RingGap.Fit
