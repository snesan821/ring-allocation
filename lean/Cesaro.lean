import Linear

/-! Finite time averages avoid any existence assumption on a stationary
law. The endpoint error below uses only the just-proved linear bound. -/
namespace RingGap
noncomputable section
open Finset

def times (H : ℕ) [NeZero H] : Avg ℕ where
  eval f := (∑ i ∈ range H, f i) / (H:ℝ)
  const c := by
    have hp := NeZero.pos H
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  add f g := by rw [sum_add_distrib,add_div]
  scale c f := by rw [← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

variable {n : ℕ} [NeZero n] (H : ℕ) [NeZero H]

def start (n : ℕ) [NeZero n] : Avg (State n) := (times H).bind fun i => chain i 0

def after (E : Avg (State n)) (j : ℕ) : Avg (State n) := E.bind (chain j)

theorem start_eq (f : State n → ℝ) :
    start H n f = (∑ i ∈ range H, chain i (0 : State n) f) / (H:ℝ) := rfl

theorem after_eq (E : Avg (State n)) (j : ℕ) (f : State n → ℝ) :
    after E j f = E (fun x => chain j x f) := rfl

theorem after_compose (E : Avg (State n)) (j k : ℕ) (f : State n → ℝ) :
    after (after E j) k f = after E (j+k) f := by
  simp only [after_eq,compose]

theorem start_variation : start H n variation ≤ (n:ℝ)-1 := by
  have hp := NeZero.pos H
  rw [start_eq,div_le_iff₀ (by positivity),initial_drift]
  linarith only [(chain H (0 : State n)).ge V_pos]

theorem start_gap : start H n gap ≤ (n:ℝ)-1 :=
  ((start H n).mono gap_variation).trans (start_variation H)

theorem shift_cost (f : State n → ℝ) (j : ℕ) :
    after (start H n) j f - start H n f =
      ((∑ i ∈ range j, chain (H+i) (0 : State n) f) -
        ∑ i ∈ range j, chain i (0 : State n) f) / (H:ℝ) := by
  rw [after_eq,start_eq,start_eq,← sub_div]
  congr 1
  simp_rw [← compose, Nat.add_comm _ j]
  have h := sum_range_add (fun i => chain i (0 : State n) f) H j
  rw [Nat.add_comm H j,sum_range_add] at h
  linarith only [h]

theorem start_shift {f : State n → ℝ} (h0 : ∀ x, 0 ≤ f x) {c : ℝ}
    (h1 : ∀ i, chain i (0 : State n) f ≤ c) (j : ℕ) :
    |after (start H n) j f - start H n f| ≤ j*c/(H:ℝ) := by
  have hs (k : ℕ) : 0 ≤ ∑ i ∈ range j, chain (k+i) (0 : State n) f :=
    sum_nonneg fun _ _ => Avg.ge _ h0
  have ht (k : ℕ) : ∑ i ∈ range j, chain (k+i) (0 : State n) f ≤ j*c := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range j) fun i _ => h1 (k+i)
  rw [shift_cost,abs_div,show |(H:ℝ)| = H from abs_of_nonneg (Nat.cast_nonneg H)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  have hs' := hs 0
  have ht' := ht 0
  simp only [zero_add] at hs' ht'
  rw [abs_le]
  constructor <;> linarith only [hs',ht',hs H,ht H]

theorem shift_gap (j : ℕ) :
    |after (start H n) j gap - start H n gap| ≤ (j:ℝ)*(2*n)/H := by
  apply start_shift H gap_nonneg
  intro i
  rw [chain_eq]
  linarith only [linear (n := n) i]

theorem start_ready {k m : ℕ} (big : ((k:ℝ)+2*m)*(2*n) ≤ H) :
    after (start H n) k gap + start H n gap ≤ 2*after (start H n) m gap + 1 := by
  have hp := NeZero.pos H
  have hk := (abs_le.mp (shift_gap (n := n) H k)).2
  have hm := (abs_le.mp (shift_gap (n := n) H m)).1
  have h : (k:ℝ)*(2*n)/H + 2*((m:ℝ)*(2*n)/H) ≤ 1 := by
    rw [← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
    linarith only [big]
  linarith only [hk,hm,h]

end
end RingGap
