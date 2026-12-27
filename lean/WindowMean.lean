import ScanWindow

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k a M : ℕ} [NeZero n] {E : Avg (State n)} {C h R : ℝ}

theorem fee_mean (E : Avg (State n)) (k T : ℕ) (R : ℝ) :
    lists E k (fee T R) = k*(R*(T+1:ℝ)) + lists E k (longRuns T) := by
  rw [← (lists E k).const ((k:ℝ)*(R*(T+1:ℝ))),← Avg.add]
  exact le_antisymm (lists_mono _ _ fun xs hx => by rw [fee,hx])
    (lists_mono _ _ fun xs hx => by rw [fee,hx])

theorem Control.localFee (hc : 1 ≤ C) (hs : Control E M a C) (hk : 0 < k) (hm : 2*k ≤ M)
    (hh : 1 ≤ h) (hr : 0 ≤ R) (hr' : R*h^(2*a+2) ≤ 8*n) :
    ∃ T, h^2*lists E (2*k) (fee T R)/k ≤ 18*C*(n:ℝ)^2 := by
  obtain ⟨T,ht,hf⟩ := hs (h^2) (one_le_pow₀ hh)
  refine ⟨T,?_⟩
  have hu := hf _ hm
  push_cast at hu
  rw [fee_mean,div_le_iff₀ (by positivity)]
  push_cast
  rw [pow_add,pow_mul] at hr'
  have h1 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (k:ℝ)*R*h^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hr'
    (show 0 ≤ (k:ℝ)*C*n from mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hc))
      (Nat.cast_nonneg n))
  linarith only [hu,h1,h2]

theorem Control.cut (hs : Control E M a C) (hk : 0 < k) (hm : 2*k ≤ M) (hh : 1 ≤ h) :
    ∃ U : List (State n) → ℝ, (∀ xs, 0 ≤ U xs) ∧
      h*lists E (2*k) U ≤ 20000*C*(n:ℝ)^2 ∧
      ∀ xs, xs.length = 2*k → fuel k xs ≤ 40000*C*(n:ℝ)^2*h^a + U xs := by
  obtain ⟨T,ht,hf⟩ := hs h hh
  refine ⟨fun xs => (10000/(k:ℝ))*longRuns T xs,
    fun _ => mul_nonneg (by positivity) (long_pos _ _),?_,?_⟩
  · rw [Avg.scale]
    have hu := hf _ hm
    push_cast at hu
    field_simp
    linarith only [hu]
  intro xs hx
  have he := fee_zero T xs
  conv_rhs at he => rw [fee,hx,Nat.cast_mul,Nat.cast_ofNat]
  unfold fuel
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (k:ℝ)*n by positivity)]

theorem Control.mean (hs : Control E M a C) (hk : 0 < k) (hm : 2*k ≤ M) :
    lists E (2*k) (fuel k) ≤ 60000*C*(n:ℝ)^2 := by
  obtain ⟨U,_,hu,hf⟩ := hs.cut hk hm le_rfl
  have ht := lists_mono E (2*k) hf
  rw [Avg.add,Avg.const,one_pow] at ht
  linarith only [ht,hu]

theorem lists_bound (E : Avg (State n)) (k : ℕ) {f : List (State n) → ℝ}
    (h : ∀ xs, xs.length = k → f xs ≤ C) : lists E k f ≤ C :=
  (lists_mono E k (g := fun _ => C) h).trans_eq (Avg.const _ _)

end
end RingGap.Sharp
