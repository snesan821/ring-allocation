import Spread

/-! Deterministic recursions. The idle cost is independent of the chosen row.
The list after the split need not be independent of the earlier product. -/
namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

def traceE (xs : List (State n)) := ∑ i, energy (flat n) (pass xs (delta i))

def worst (xs : List (State n)) :=
  univ.sup' univ_nonempty fun i => tv around (pass xs (delta i))

theorem trace_step (hn : 3 ≤ n) (xs ys : List (State n)) (L b : ℝ)
    (hl : 0 ≤ L) (hb : 0 < b) {R : ℕ} (hp : 0 < R) (hr : R ≤ 2*n) :
    L * ys.length * traceE (xs ++ ys) ≤ L^2/64 * traceE xs +
    (2*n : ℝ) * (L*ys.length*(1/(R:ℝ) - flat n) + 2*L*(b+1)) +
    (128*R + 2*(L/b))*idle ys 0 := by
  let F := fun i : Mark n => pass xs (delta i)
  have law (i) : Law (F i) := (law_delta i).pass xs
  have cols (i) : ∑ j, F j i = 1 := columns xs delta (by simp [delta]) i
  have ht := toll_sum L b R hl hb _ (local_sum R) ys 0 (fun _ => le_rfl) F law cols
  have each (i : Mark n) :
      L * ys.length * energy (flat n) (pass (xs ++ ys) (delta i)) ≤
        L^2/64 * energy (flat n) (F i) +
        (L*ys.length*(1/(R:ℝ) - flat n) + 2*L*(b+1)) + toll L b (localMass R) ys (F i) 0 := by
    have h := product hn hl hb (flat n)
      (fun f => energy (flat n) f - (1/(R:ℝ) - flat n)) _
      (fun x f => sub_le_sub (energy_mono (pick x) f (flat n)) le_rfl)
      (local_unit hn hr) (spread hn hp hr) ys (F i) (law i)
    have hu := tv_bound around (F i) (law i).pos (law i).mass
    rw [pass_append]
    dsimp only [F] at *
    linarith only [h,mul_le_mul_of_nonneg_left hu (show 0 ≤ L*(b+1) by positivity)]
  have h := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, card_mark,
    Nat.cast_mul, Nat.cast_ofNat, ← mul_sum, ← mul_sum] at h
  unfold traceE
  dsimp only [F] at ht h
  linarith only [h,ht]

theorem toll_one (L b : ℝ) (hl : 0 ≤ L) (hb : 0 < b)
    (ys : List (State n)) (f a : Row n) (hf : Law f) (ha : ∀ i, 0 ≤ a i) :
    toll L b (fun _ _ => 1) ys f a ≤ (128 + 2*(L/b))*idle ys a := by
  induction ys generalizing f a with
  | nil => simp [toll,idle]
  | cons x ys ih =>
    rw [toll,idle,mul_add,mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (ih _ _ (hf.step x) (age_nonneg ha x))
    apply mul_le_mul_of_nonneg_right _ (by linarith [ha i])
    have h : diff around f i ≤ 2 := by
      rw [diff,abs_le]
      constructor <;> linarith [hf.pos i, hf.pos (around i), hf.entry i, hf.entry (around i)]
    linarith only [mul_le_mul_of_nonneg_left h (div_nonneg hl hb.le)]

theorem worst_bound (xs : List (State n)) : worst xs ≤ 2 := by
  apply sup'_le
  exact fun i _ => tv_bound around _ ((law_delta i).pass xs).pos ((law_delta i).pass xs).mass

theorem worst_step (hn : 3 ≤ n) (xs ys : List (State n)) (L : ℝ)
    (hlen : (ys.length:ℝ) = L) (hl : 64 ≤ L) :
    L^2 * worst (xs ++ ys) ≤ L^2/16 * worst xs + 256 * idle ys 0 := by
  have hp : 0 < L := by linarith
  have hb : 0 < L/64 := by positivity
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun j => tv around (pass (xs ++ ys) (delta j)))
  unfold worst
  rw [he,pass_append]
  let f := pass xs (delta i)
  have hf := (law_delta i).pass xs
  have hu : tv around f ≤ worst xs := le_sup'
    (fun j => tv around (pass xs (delta j))) (mem_univ i)
  have h := product hn hp.le hb (flat n) (tv around) (fun _ _ => 1)
    (fun x g => tv_mono x g hn) (by simp) (by simp [tv]) ys f hf
  have ht := toll_one L _ hp.le hb ys f 0 hf (fun _ => le_rfl)
  rw [show L/(L/64) = 64 by field_simp] at ht
  rw [hlen] at h
  have hv : 0 ≤ tv around f := sum_nonneg fun _ _ => abs_nonneg _
  change L^2 * tv around (pass ys f) ≤ L^2/16 * worst xs + _
  linarith only [h, ht, mul_le_mul_of_nonneg_left (energy_tv hn f hf) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hu (sq_nonneg L), mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hp.le hv),
    mul_nonneg (sq_nonneg L) hv]

theorem column_bound (hn : 3 ≤ n) (xs : List (State n)) (i : Mark n) :
    (∑ j, (pass xs (delta j) i - flat n)^2) ≤ worst xs.reverse := by
  simp only [transpose xs]
  exact (energy_tv hn _ ((law_delta i).pass xs.reverse)).trans
    (le_sup' (fun j => tv around (pass xs.reverse (delta j))) (mem_univ i))

end
end RingGap
