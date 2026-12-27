import WindowFuel

namespace RingGap.Sharp
noncomputable section
open Finset Lift
variable {n k : ℕ} [NeZero n]

theorem split_entry (xs ys : List (State n)) (i j : Mark n) :
    col (xs++ys) j i = ∑ v, (pass xs (delta i) v - flat n) *
      (pass ys.reverse (delta j) v - flat n) := by
  let f := pass xs (delta i)
  let g := pass ys.reverse (delta j)
  have hf : Law f := (law_delta _).pass _
  have hg : Law g := (law_delta _).pass _
  have he : pass ys f j = ∑ v, f v*g v := by
    simpa [delta,mul_ite,g] using pass_dual ys f (delta j)
  rw [col,pass_append,he]
  change _ = ∑ v, (f v - flat n)*(g v - flat n)
  have := NeZero.pos n
  have hp : (2*n:ℝ)*flat n = 1 := mul_one_div_cancel (by positivity)
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,hf.mass,hg.mass,
    sum_const,card_univ,card_mark,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [congrArg (fun z => z*flat n) hp]

theorem energy_worst (hn : 3 ≤ n) (xs : List (State n)) (i : Mark n) :
    energy (flat n) (pass xs (delta i)) ≤ worst xs :=
  (energy_tv hn _ ((law_delta i).pass xs)).trans
    (le_sup' (fun i => tv around (pass xs (delta i))) (mem_univ i))

theorem peak_product (hn : 3 ≤ n) (xs ys : List (State n)) :
    peak (xs++ys) ≤ 2*n*(worst xs*worst ys.reverse) := by
  apply sup'_le
  intro j _
  have he (i : Mark n) : col (xs++ys) j i ^ 2 ≤ worst xs*worst ys.reverse := by
    rw [split_entry]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_mul (energy_worst hn _ i) (energy_worst hn _ j)
      (sum_nonneg fun _ _ => sq_nonneg _) (worst_nonneg _)
  simpa only [sum_const,card_univ,card_mark,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] using
    sum_le_sum (s := univ) fun i _ => he i

theorem coarse (hn : 3 ≤ n) (hk : 0 < k) {xs : List (State n)} {s : ℕ}
    (hs : k ≤ s) (hx : s ≤ xs.length) :
    k*peak (xs.take s) ≤ fuel k xs := by
  refine (mul_le_mul_of_nonneg_left (peak_coarse hn _) (Nat.cast_nonneg k)).trans
    (funded hn hk ?_ ?_)
  · rw [List.length_reverse,List.length_take,min_eq_left hx]; omega
  rw [fee_rev]
  exact fee_prefix _ (by positivity) _ _

theorem late (hn : 3 ≤ n) (hk : 2 ≤ k) {xs : List (State n)} {s : ℕ}
    (hs : k ≤ s) (hx : s ≤ xs.length) :
    (k:ℝ)^2*peak (xs.take s) ≤ 2*n*fuel k xs^2 := by
  have he : (xs.take s).length = s := by rw [List.length_take,min_eq_left hx]
  obtain ⟨u,v,hu,_,h1,h2,h3⟩ := halves (xs.take s) (by omega)
  rw [hu,List.length_append] at he
  have h := fee_prefix 0 (show (0:ℝ) ≤ 2*n by positivity) xs s
  rw [hu] at h ⊢
  have hl := funded hn (show 0 < k by omega) (ys := u) (by omega)
    ((fee_left _ (by positivity) _ _).trans h)
  have hr := funded hn (show 0 < k by omega) (xs := xs) (ys := v.reverse)
    (by rw [List.length_reverse]; omega) (by rw [fee_rev]; exact (fee_right _ (by positivity) _ _).trans h)
  have hm := mul_le_mul hl hr (mul_nonneg (Nat.cast_nonneg k) (worst_nonneg _)) (fuel_pos _ _)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (peak_product hn u v) (sq_nonneg (k:ℝ))]

end
end RingGap.Sharp
