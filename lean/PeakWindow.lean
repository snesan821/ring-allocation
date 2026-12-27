import WindowMean

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k M a R : ℕ} [NeZero n] {E : Avg (State n)} {C h : ℝ}

omit [NeZero n] in
theorem window_pos {f : List (State n) → ℝ} (hp : ∀ xs, 0 ≤ f xs)
    (k : ℕ) (xs : List (State n)) : 0 ≤ windowSum k f xs := sum_nonneg fun _ _ => hp _

omit [NeZero n] in
theorem sum_window {f : List (State n) → ℝ} {B : ℝ} (hk : 0 < k) (xs : List (State n))
    (hs : ∀ s, k ≤ s → s < 2*k → h*k*f (xs.take s) ≤ B) :
    h*windowSum k f xs ≤ B := by
  have ht := sum_le_sum (s := range k) fun s h =>
    hs (k+s) (by omega) (by have := mem_range.mp h; omega)
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_comm h,mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < k)

theorem peak_window (hn : 3 ≤ n) (hk : 0 < k) (xs : List (State n))
    (hx : xs.length = 2*k) : windowSum k peak xs ≤ fuel k xs := by
  simpa only [one_mul] using sum_window (f := peak) (h := 1) (B := fuel k xs) hk xs
    (fun _ hs ht => by rw [one_mul]; exact coarse hn hk hs (by omega))

theorem peak_ceiling (k : ℕ) (xs : List (State n)) : windowSum k peak xs ≤ k := by
  simpa only [windowSum,sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := range k) fun s _ => peak_unit (xs.take (k+s))

theorem window_compare (R k : ℕ) (xs : List (State n)) :
    windowSum k (modulus R) xs ≤ 4*windowSum k peak xs := by
  rw [windowSum,windowSum,mul_sum]
  exact sum_le_sum fun _ _ => min_le_left _ _

theorem early_mean (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C) (hk : 2 ≤ k)
    (hm : 2*k ≤ M) (hh : 1 ≤ h) (hp : 0 < R) (hr : R ≤ 2*n)
    (hR : R*h^(2*a+2) ≤ 8*n) (hu : h*k ≤ (n:ℝ)^2*R) :
    h * lists E (2*k) (windowSum k peak) ≤ 300000*C*(n:ℝ)^2 := by
  have hk' : 0 < k := by omega
  obtain ⟨T,ht⟩ := hs.localFee hc hk' hm hh (Nat.cast_nonneg R) hR
  have hb := lists_mono E (2*k) (f := fun xs => h * windowSum k peak xs)
    (g := fun xs => h*k*(1/(R:ℝ)) + 4*fuel k xs + 258*h^2*fee T R xs/k) fun xs hx =>
      sum_window hk' xs fun s h1 h2 => early hn hk hp hr (zero_lt_one.trans_le hh) T h1 (by omega)
  simp only [div_eq_mul_inv,Avg.scale,Avg.add,Avg.right,Avg.const] at hb ht
  have he : h*k*(1/(R:ℝ)) ≤ (n:ℝ)^2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact hu
  rw [div_eq_mul_inv] at he
  linarith only [hb,ht,he,hs.mean hk' hm,mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ)),
    sq_nonneg (n:ℝ)]

def width (a : ℕ) := 2*a+3

theorem early_window (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C)
    (hk : 0 < k) (hm : 2*k ≤ M) (hh : 1 ≤ h) (he : k*h^(width a) ≤ (n:ℝ)^3) :
    h * lists E (2*k) (windowSum k peak) ≤ 300000*C*(n:ℝ)^2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := zero_lt_one.trans_le hh
  have h0 : 0 < (n:ℝ) := by positivity
  have small (hu : h*k ≤ (n:ℝ)^2) :
      h * lists E (2*k) (windowSum k peak) ≤ 300000*C*(n:ℝ)^2 := by
    have ht := (lists E (2*k)).le (peak_ceiling k)
    linarith only [hu,mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_right hc (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  by_cases ht : k < 2
  · rw [show k=1 by omega,Nat.cast_one,one_mul] at he
    have hh' := (pow_le_pow_right₀ hh (show 3 ≤ width a by unfold width; omega)).trans he
    have hm' : h ≤ (n:ℝ) := le_of_not_gt fun h => not_lt_of_ge hh'
      (pow_lt_pow_left₀ h h0.le (by decide))
    apply small
    rw [show k=1 by omega,Nat.cast_one,mul_one]
    exact hm'.trans (by nlinarith only [hn'])
  let H := h^(2*a+2)
  have hH : 1 ≤ H := one_le_pow₀ hh
  have hH' := zero_lt_one.trans_le hH
  rw [width,pow_succ] at he
  change (k:ℝ)*(H*h) ≤ _ at he
  rcases le_or_gt H (n:ℝ) with hl|hl
  · let r := ⌈(n:ℝ)/H⌉₊
    have hu : (r:ℝ)*H ≤ 2*n := by
      have hc' : (r:ℝ) < n/H+1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [mul_lt_mul_of_pos_right hc' hH',hl,div_mul_cancel₀ (n:ℝ) hH'.ne']
    have hr : (r:ℝ) ≤ 2*n :=
      (le_mul_of_one_le_right (by positivity) hH).trans hu
    refine early_mean (R := r) hn hc hs (by omega) hm hh (Nat.ceil_pos.mpr (by positivity))
      (by exact_mod_cast hr) (by change (r:ℝ)*H ≤ _; linarith only [hu,h0]) ?_
    have hh' : (n:ℝ) ≤ r*H := (div_le_iff₀ hH').mp (Nat.le_ceil _)
    apply le_of_mul_le_mul_right _ hH'
    linarith only [he,mul_le_mul_of_nonneg_left hh' (sq_nonneg (n:ℝ))]
  apply small
  apply le_of_mul_le_mul_right _ h0
  linarith only [he,mul_le_mul_of_nonneg_left hl.le (show 0 ≤ h*k by positivity)]

end
end RingGap.Sharp
