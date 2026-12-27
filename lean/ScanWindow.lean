import EarlyPeak

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k R : ℕ} [NeZero n] {g : ℝ}

def windowSum (k : ℕ) (f : List (State n) → ℝ) (xs : List (State n)) :=
  ∑ s ∈ range k, f (xs.take (k+s))

omit [NeZero n] in
theorem prefix_split (k s : ℕ) (xs : List (State n)) :
    xs.take (k+s) = xs.take k ++ (xs.drop k).take s := by
  have ht := List.take_append_drop k (xs.take (k+s))
  rw [List.take_take,min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left] at ht
  exact ht.symm

theorem scan_window (hn : 3 ≤ n) (hk : 0 < k) (hr : R ≤ 2*n)
    (hg : 0 < g) (T : ℕ) (xs : List (State n)) (hx : xs.length = 2*k) :
    g * windowSum k (osc R) xs ≤
      2*n*(2*fuel k xs + 129*g^2*fee T R xs/k) := by
  let u := xs.take k
  let v := xs.drop k
  have hu : u.length = k := by unfold u; rw [List.length_take]; omega
  have hv : v.length = k := by unfold v; rw [List.length_drop]; omega
  have hf := funded hn hk (ys := u) (by omega) (fee_prefix 0 (by positivity) xs k)
  have he : fee T R v ≤ fee T R xs := by
    simpa [u,v] using fee_right T (Nat.cast_nonneg (α := ℝ) R) u v
  have hw (s : ℕ) : ∃ j, osc R (xs.take (k+s)) ≤ scan R (xs.take (k+s)) j := by
    obtain ⟨j,_,h⟩ := exists_mem_eq_sup' univ_nonempty (scan R (xs.take (k+s)))
    exact ⟨j,(min_le_right _ _).trans_eq h⟩
  choose a ha using hw
  let Z (s) := localMass R (delta (a s))
  let F (i : Mark n) (s : ℕ) := assess (Z s) (pass (xs.take (k+s)) (delta i))
  have hi (i : Mark n) : g * ∑ s ∈ range k, F i s ≤
      2*fuel k xs + 129*g^2*fee T R xs/k := by
    have h := local_toll hn (show 0 ≤ (k:ℝ)/g by positivity) T v Z
      (fun _ => sliding_weight hn hr _ (law_delta _)) ((law_delta i).pass u)
    rw [hv] at h
    have hs := (mul_le_mul_of_nonneg_left
      (le_sup' (fun i => tv around (pass u (delta i))) (mem_univ i))
      (Nat.cast_nonneg k)).trans hf
    have ht : (k:ℝ)/g * ∑ s ∈ range k, F i s ≤
        2*((k:ℝ)/g)^2 * tv around (pass u (delta i)) + 129*fee T R xs := by
      simp only [F,prefix_split k,pass_append]
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))
    field_simp at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)]
  have h := sum_le_sum (s := univ) fun i _ => hi i
  rw [← mul_sum,sum_comm,sum_const,card_univ,card_mark,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ha s) hg.le).trans h

theorem modulus_window (hn : 3 ≤ n) (hk : 0 < k) (R : ℕ) (xs : List (State n))
    (hx : xs.length = 2*k) :
    k * windowSum k (modulus R) xs ≤ fuel k xs * windowSum k (osc R) xs := by
  rw [windowSum,windowSum,mul_sum,mul_sum]
  apply sum_le_sum
  intro s hs
  have hl := mem_range.mp hs
  have hw := funded hn hk (ys := xs.take (k+s)) (by rw [List.length_take]; omega)
    (fee_prefix _ (by positivity) xs _)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (osc_pos _ _))

end
end RingGap.Sharp
