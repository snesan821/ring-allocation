import WaitSeries

namespace RingGap.Sharp
noncomputable section
open Finset Real
variable {n M : ℕ} [NeZero n] {E : Avg (State n)} {d C : ℝ}

def lists (E : Avg (State n)) (k : ℕ) : Avg (List (State n)) :=
  E.bind fun x => (history k x).map Prod.fst

theorem lists_mono (E : Avg (State n)) (k : ℕ) {f g : List (State n) → ℝ}
    (h : ∀ xs, xs.length = k → f xs ≤ g xs) :
    lists E k f ≤ lists E k g :=
  E.mono fun x => hist_mono k x (f := fun t => f t.1) (g := fun t => g t.1) (fun t => h t.1)

def Control (E : Avg (State n)) (M a : ℕ) (C : ℝ) : Prop :=
  ∀ h : ℝ, 1 ≤ h → ∃ T : ℕ, (T:ℝ)+1 ≤ C*n*h^a ∧
    ∀ k ≤ M, h * lists E k (longRuns T) ≤ C*k*(n:ℝ)^2

theorem long_pos (T : ℕ) (xs : List (State n)) : 0 ≤ longRuns T xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (excess_pos _ _) ih

theorem control (hd : 0 < d) (hc : 1 ≤ C) :
    ∃ (a : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      ∀ (M : ℕ) (E : Avg (State n)), Regular E M d C → Control E M a D := by
  let b := min (3/2) ((2:ℝ)^d)
  have hb : 1 < b := lt_min (by norm_num) (one_lt_rpow (by norm_num) hd)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt 4 hb
  let D := max (10^5) (10^7*C*b/(b-1))
  have hD : 10^5 ≤ D := le_max_left _ _
  have hB := (div_le_iff₀' (sub_pos.mpr hb)).mp (show 10^7*C*b/(b-1) ≤ D from le_max_right _ _)
  refine ⟨a,D,by linarith only [hD],?_⟩
  intro n inst hn M E hs h hh
  obtain ⟨j,hj,hj'⟩ := threshold_index hb hh ha.le
  have hp := zero_lt_one.trans_le hh
  refine ⟨span n j,?_,?_⟩
  · unfold span
    push_cast
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right hD (show 0 ≤ (n:ℝ)*h^a by positivity),
      one_le_mul_of_one_le_of_one_le hn' (one_le_pow₀ (n := a) hh)]
  intro k hk
  have ht (l u : ℕ) (hl : l+u ≤ M) :
      ∑ i ∈ range (u-span n j), after E l (misses (span n j+i+1)) ≤ D*(n:ℝ)^2/h := by
    rw [le_div_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left hj (sum_nonneg fun i _ =>
      Avg.ge _ (misses_pos _))) ?_
    exact series hn hs hd hc hb (min_le_left _ _) (min_le_right _ _)
      (by linarith only [hD]) hB l u hl j
  have hu : lists E k (longRuns (span n j)) ≤ k*(D*(n:ℝ)^2/h) :=
    aggregate ht 0 k (by omega)
  rw [← mul_div_assoc,le_div_iff₀ hp] at hu
  linarith only [hu]

end
end RingGap.Sharp
