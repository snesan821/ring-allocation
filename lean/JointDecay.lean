import ScaleDistance

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k M a j : ℕ} [NeZero n] {E : Avg (State n)} {C h : ℝ}
    {f : List (State n) → ℝ}

inductive Probe (n : ℕ) [NeZero n] : ℕ → (List (State n) → ℝ) → Prop where
  | global : Probe n 0 peak
  | localArc {j R : ℕ} (hr : R ≤ 2*n) (hj : R*(2:ℝ)^j ≤ 8*n) : Probe n j (modulus R)

theorem Probe.bounds (hf : Probe n j f) (xs : List (State n)) :
    0 ≤ f xs ∧ f xs ≤ 4*peak xs := by
  cases hf with
  | global => exact ⟨peak_pos _,by linarith only [peak_pos xs]⟩
  | localArc => exact ⟨modulus_pos _ _,min_le_left _ _⟩

theorem Probe.compare (hf : Probe n j f) (E : Avg (State n)) (k : ℕ) :
    lists E (2*k) (windowSum k f) ≤ 4 * lists E (2*k) (windowSum k peak) := by
  rw [← Avg.scale]
  apply Avg.mono
  intro xs
  rw [windowSum,windowSum,mul_sum]
  exact sum_le_sum fun _ _ => (hf.bounds _).2

theorem Probe.saving (hf : Probe n j f) (hn : 3 ≤ n) (hc : 1 ≤ C) (hs : Control E M a C)
    (m : ℕ) (hm : 2*2^m ≤ M) (hh : 1 ≤ h)
    (he : 2*h^(width a+resolution a) ≤ (2:ℝ)^max j (distance (center n) m)) :
    h*lists E (2*2^m) (windowSum (2^m) f) ≤ 10^12*C^2*(n:ℝ)^2 := by
  have hp := zero_lt_one.trans_le hh
  have ht := mul_le_mul_of_nonneg_left (hf.compare E (2^m)) hp.le
  have h1 := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [hc])
    (sq_nonneg (n:ℝ))
  have h2 : 0 ≤ C^2*(n:ℝ)^2 := by positivity
  have short (h0 : ((2^m:ℕ):ℝ)*h^(width a) ≤ (n:ℝ)^3) :
      h*lists E (2*2^m) (windowSum (2^m) f) ≤ 10^12*C^2*(n:ℝ)^2 := by
    linarith only [early_window hn hc hs (by positivity) hm hh h0,ht,h1,h2]
  rcases le_or_gt j (distance (center n) m) with hj|hj
  · rw [max_eq_right hj] at he
    have hw := pow_le_pow_right₀ hh (Nat.le_add_right (width a) (resolution a))
    rcases distant hn m (by positivity : 0 ≤ h^width a)
      (by linarith only [hw,he]) with h0|h0
    · exact short h0
    linarith only [late_window hn hc hs hm hh h0,ht,h2]
  rw [max_eq_left hj.le] at he
  cases hf with
  | global => omega
  | @localArc _ R hr hl =>
    rcases le_total (((2^m:ℕ):ℝ)*h^width a) ((n:ℝ)^3) with hu|hu
    · exact short hu
    have hw := pow_le_pow_right₀ hh (Nat.le_add_left (resolution a) (width a))
    have hv := (mul_le_mul_of_nonneg_left (show h^resolution a ≤ (2:ℝ)^j by
      linarith only [he,hw,show 0 ≤ h^resolution a by positivity]) (Nat.cast_nonneg R)).trans hl
    linarith only [spatial hn hc hs (by positivity) hm hh hu hr hv,h2]

def Gain (E : Avg (State n)) (M : ℕ) (D : ℝ) : Prop :=
  ∀ j f, Probe n j f → ∀ m : ℕ, 2*2^m ≤ M →
    weight (max j (distance (center n) m)) * lists E (2*2^m) (windowSum (2^m) f) ≤
      D*(n:ℝ)^2

theorem gain (a : ℕ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (M : ℕ) (E : Avg (State n)),
      Control E M a C → Gain E M D := by
  obtain ⟨A,ha,hb⟩ := weight_cost (width a + resolution a)
  have hC : 1 ≤ C^2 := one_le_pow₀ hc
  refine ⟨10^12*C^2+240000*C*A,?_,?_⟩
  · linarith only [hC,one_le_mul_of_one_le_of_one_le hc ha]
  intro n inst hn M E hs j f hf m hm
  let u := max j (distance (center n) m)
  have ht := weight_one u
  have hp : 0 ≤ C^2*(n:ℝ)^2 := by positivity
  have hq : 0 ≤ C*A*(n:ℝ)^2 := mul_nonneg
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hc ha)) (sq_nonneg _)
  rcases le_total (2*(weight u)^(width a+resolution a)) ((2:ℝ)^u) with he|he
  · linarith only [hf.saving hn hc hs m hm ht he,hq]
  have hu := lists_mono E _ (peak_window hn (k := 2^m) (by positivity))
  have hv := mul_le_mul_of_nonneg_left (hu.trans (hs.mean (by positivity) hm))
    (show (0:ℝ) ≤ 4 by norm_num)
  have hw := mul_le_mul_of_nonneg_left ((hf.compare E _).trans hv) (zero_le_one.trans ht)
  have hz := mul_le_mul_of_nonneg_right (hb _ he) (show 0 ≤ C*(n:ℝ)^2 from
    mul_nonneg (zero_le_one.trans hc) (sq_nonneg _))
  linarith only [hw,hz,hp]

end
end RingGap.Sharp
