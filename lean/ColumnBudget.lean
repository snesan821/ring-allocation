import ListWindows

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n H M : ℕ} [NeZero n] [NeZero H] {C d : ℝ}

theorem shift_average {f : State n → ℝ} (hp : ∀ x, 0 ≤ f x) {s : ℕ} (hs : s ≤ H) :
    after (start H n) s f ≤ 2*start (2*H) n f := by
  have ht := NeZero.pos H
  let g (i) := chain i (0 : State n) f
  have he := sum_le_sum_of_subset_of_nonneg (range_mono (show s+H ≤ 2*H by omega))
    (fun i _ _ => show 0 ≤ g i from Avg.ge _ hp)
  rw [sum_range_add] at he
  have hu : 0 ≤ ∑ i ∈ range s, g i := sum_nonneg fun _ _ => Avg.ge _ hp
  rw [after_eq,start_eq,start_eq]
  simp_rw [← compose,Nat.add_comm _ s]
  push_cast
  field_simp
  unfold g at *
  linarith only [he,hu]

def Budget (E : Avg (State n)) (M : ℕ) (C : ℝ) : Prop :=
  ∀ j f, Probe n j f → 2^j ≤ 2*n → ∀ m ≤ M,
    ((j:ℝ)+1)^8 * (∑ s ∈ range m, block E m s (fun t => f t.1)) ≤ C*(n:ℝ)^2

theorem budget (hd : 0 < d) (hc : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      ∀ (M H : ℕ) [NeZero H], M ≤ H → Regular (start (2*H) n) (2*M) d C →
        Budget (start H n) M B := by
  obtain ⟨a,D,hD,hc'⟩ := control hd hc
  obtain ⟨A,hA,ha⟩ := gain a hD
  obtain ⟨P,hP,hp⟩ := poly_exp 8 (by norm_num : (1:ℝ) < 2)
  let B := A+2*P
  have hb : 1 ≤ B := by unfold B; linarith
  refine ⟨16*B,by linarith only [hb],?_⟩
  intro n inst hn M H inst' hM hs j f hf hj m hm
  have hg := ha n hn _ _ (hc' n hn _ _ hs)
  have hg' : Gain (start (2*H) n) (2*M) B := fun i g hi l hl =>
    (hg _ _ hi _ hl).trans (mul_le_mul_of_nonneg_right
      (by unfold B; linarith only [hP]) (sq_nonneg _))
  have h0 : ((j:ℝ)+1)^8 ≤ B*(n:ℝ)^2 := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    have h2 : (2:ℝ)^j ≤ 2*(n:ℝ)^2 := by
      have h3 : (2:ℝ)^j ≤ 2*n := by exact_mod_cast hj
      nlinarith only [h1,h3]
    unfold B
    linarith only [hp j,mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hP),
      mul_nonneg (zero_le_one.trans hA) (sq_nonneg (n:ℝ))]
  have h1 (s) (_ : s ∈ range m) :
      block (start H n) m s (fun t => f t.1) ≤ 2*lists (start (2*H) n) s f :=
    shift_average (s := m-1-s) (H := H) (f := fun x => history s x (fun t => f t.1))
      (fun x => Avg.ge _ fun _ => (hf.bounds _).1) (by omega)
  have h2 := sum_le_sum h1
  rw [← mul_sum] at h2
  linarith only [hg'.total hb hf hm h0,mul_le_mul_of_nonneg_left h2
    (show 0 ≤ ((j:ℝ)+1)^8 by positivity)]

end
end RingGap.Sharp
