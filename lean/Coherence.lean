import Opposition

namespace RingGap.Valley
noncomputable section
open Finset Filter
open scoped Fin.NatCast
variable {n H : ℕ} [NeZero n] [NeZero H] {t : ℝ}

/-- A pair of steep opposite signs in r consecutive edges, including
intervals crossing the seam. -/
def opposite (i : Fin n) (r : ℕ) (L : ℝ) (x : State n) : Prop :=
  (∃ k < r, L < slope (i+(k:Fin n)) x) ∧ (∃ k < r, slope (i+(k:Fin n)) x < -L)

open Classical in
def bad (i : Fin n) (r : ℕ) (L : ℝ) (x : State n) := if opposite i r L x then (1:ℝ) else 0

theorem bad_test (i : Fin n) (r : ℕ) (L : ℝ) : Test 1 (bad i r L) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x c => ?_⟩
  · unfold bad; split <;> norm_num
  · unfold bad; split <;> norm_num
  · have he : opposite i r L (fun j => x j+c) ↔ opposite i r L x := by
      simp [opposite,slope,load]
    unfold bad
    split <;> split <;> tauto

theorem cover (i : Fin n) (r : ℕ) (L : ℝ) (x : State n) :
    bad i r L x ≤ ∑ k ∈ range r, ∑ d ∈ range r, ∑ b : Bool,
      pairEvent (i+(k:Fin n)) d b L x := by
  have pos (k d : ℕ) (b : Bool) : 0 ≤ pairEvent (i+(k:Fin n)) d b L x := by
    unfold pairEvent; split <;> norm_num
  have pd (k d : ℕ) : 0 ≤ ∑ b, pairEvent (i+(k:Fin n)) d b L x :=
    sum_nonneg fun b _ => pos k d b
  have pk (k : ℕ) : 0 ≤ ∑ d ∈ range r, ∑ b, pairEvent (i+(k:Fin n)) d b L x :=
    sum_nonneg fun d _ => pd k d
  unfold bad
  split
  next h =>
    have one (k l : ℕ) (hk : k ≤ l) (hl : l < r) (b : Bool)
        (h1 : L < tilt (i+(k:Fin n),b) x) (h2 : L < tilt (i+(l:Fin n),!b) x) :
        1 ≤ ∑ k ∈ range r, ∑ d ∈ range r, ∑ b, pairEvent (i+(k:Fin n)) d b L x := by
      refine le_trans ?_ (single_le_sum (fun k _ => pk k) (mem_range.mpr (hk.trans_lt hl)))
      refine le_trans ?_ (single_le_sum (fun d _ => pd k d)
        (mem_range.mpr (show l-k < r by omega)))
      refine le_trans ?_ (single_le_sum (fun a _ => pos k (l-k) a) (mem_univ b))
      have he : i+(k:Fin n)+((l-k:ℕ):Fin n) = i+(l:Fin n) := by
        rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le hk]
      have hd : L < depth (i+(k:Fin n)) (l-k) b x := by
        rw [depth,he]
        exact lt_min h1 h2
      rw [pairEvent,ite_eq_left hd]
    obtain ⟨⟨k,hk,hp⟩,l,hl,hm⟩ := h
    have he : L < tilt (i+(l:Fin n),true) x := by
      change L < load (i+(l:Fin n)+1) x - load (i+(l:Fin n)) x
      unfold slope at hm
      linarith
    rcases le_total k l with h|h
    · exact one k l h hl false hp he
    · exact one l k h hk true he hp
  exact sum_nonneg fun k _ => pk k

theorem finite_bound (hn : 3 ≤ n) (i : Fin n) (r : ℕ) (ht : 1 ≤ t) (hr : (r:ℝ) ≤ t)
    (h : Long n H ⌈(n:ℝ)*(t^37)^2⌉₊) :
    t^72 * start H n (bad i r (level t)) ≤ 2*r^2*coefficient := by
  have hu := (start H n).mono (cover i r (level t))
  simp only [Avg.sum] at hu
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t^72)).trans ?_
  simp only [mul_sum]
  have each (k d : ℕ) (hd : d ∈ range r) (b : Bool) :=
    pair_bound hn (i+(k:Fin n)) d b ht ((Nat.cast_le.mpr (mem_range.mp hd).le).trans hr) h
  have hh := sum_le_sum (s := range r) fun k _ =>
    sum_le_sum (s := range r) fun d hd => sum_le_sum (s := univ) fun b _ => each k d hd b
  refine hh.trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_bool,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem coherence (hn : 3 ≤ n) {μ : Weights (State n)} (s : Invariant μ)
    (i : Fin n) (r : ℕ) (ht : 1 ≤ t) (hr : (r:ℝ) ≤ t) :
    t^72 * μ.mean (bad i r (level t)) ≤ 2*r^2*coefficient := by
  have hp : 0 < t := by linarith
  rw [← le_div_iff₀' (by positivity : 0 < t^72)]
  apply empirical_bound s (bad_test _ _ _)
  filter_upwards [eventually_long n ⌈(n:ℝ)*(t^37)^2⌉₊] with k hk
  exact (le_div_iff₀' (by positivity : 0 < t^72)).mpr (finite_bound hn i r ht hr hk)

end
end RingGap.Valley
