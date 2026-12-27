import LatePeak

namespace RingGap.Sharp
noncomputable section
open Finset
variable {n k R : ℕ} [NeZero n] {L h : ℝ}

theorem energy_pass (xs : List (State n)) (f : Row n) :
    energy (flat n) (pass xs f) ≤ energy (flat n) f := by
  induction xs generalizing f with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (energy_mono _ _ _)

theorem smooth_row (hn : 3 ≤ n) (hp : 0 < R) (hr : R ≤ 2*n)
    (hl : 0 ≤ L) (T : ℕ) (xs : List (State n)) {f : Row n} (hf : Law f) :
    L*xs.length*(energy (flat n) (pass xs f) - 1/(R:ℝ)) ≤
      2*L^2*tv around f + 129 * fee T R xs := by
  let g (j : ℕ) := pass (xs.take j) f
  let Z (j : ℕ) := localMass R (g j)
  have he (j : ℕ) (_ : j ∈ range xs.length) :
      energy (flat n) (pass xs f) - 1/(R:ℝ) ≤ assess (Z j) (g j) := by
    have ht := energy_pass (xs.drop j) (g j)
    unfold g at ht
    rw [← pass_append,List.take_append_drop] at ht
    refine le_trans ?_ (spread hn hp hr (g j) (hf.pass _))
    unfold g
    linarith only [ht,show 0 ≤ flat n by unfold flat; positivity]
  have h0 := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul] at h0
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h0 hl).trans
    (local_toll hn hl T xs Z (fun _ => sliding_weight hn hr _ (hf.pass _)) hf)

private theorem scalar {k m w F p t A : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : k ≤ 2*m) (hw : k*w ≤ F) (hf : 0 ≤ F) (ht : 0 ≤ t)
    (he : (k/h)*m*(p-A) ≤ 2*(k/h)^2*w + 129*t) :
    h*k*p ≤ h*k*A + 4*F + 258*h^2*t/k := by
  rcases le_total p A with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left hp (mul_pos hh hk).le,hf,
      show 0 ≤ 258*h^2*t/k by positivity]
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hw hk.le,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_pos hk hh).le (sub_nonneg.mpr hp))]

theorem early (hn : 3 ≤ n) (hk : 2 ≤ k) (hp : 0 < R) (hr : R ≤ 2*n)
    (hh : 0 < h) (T : ℕ) {xs : List (State n)} {s : ℕ} (hs : k ≤ s) (hx : s ≤ xs.length) :
    h*k*peak (xs.take s) ≤ h*k*(1/(R:ℝ)) + 4*fuel k xs + 258*h^2*fee T R xs/k := by
  have hk' : 0 < k := by omega
  have hs' : (xs.take s).reverse.length = s := by
    rw [List.length_reverse,List.length_take,min_eq_left hx]
  obtain ⟨u,v,hu,_,h1,h2,h3⟩ := halves (xs.take s).reverse (by omega)
  rw [hu,List.length_append] at hs'
  have hm : (k:ℝ) ≤ 2*v.length := by exact_mod_cast (show k ≤ 2*v.length by omega)
  have h0 := fee_prefix 0 (show (0:ℝ) ≤ 2*n by positivity) xs s
  rw [← fee_rev,hu] at h0
  have hw := funded hn hk' (ys := u) (by omega) ((fee_left _ (by positivity) _ _).trans h0)
  have hv := fee_prefix T (Nat.cast_nonneg (α := ℝ) R) xs s
  rw [← fee_rev,hu] at hv
  have hf := (fee_right _ (Nat.cast_nonneg (α := ℝ) R) u v).trans hv
  rw [← le_div_iff₀' (show 0 < h*k by positivity)]
  apply peak_energy
  intro i
  rw [le_div_iff₀' (show 0 < h*k by positivity),hu,pass_append]
  refine scalar hh (by positivity) hm ?_ (fuel_pos _ _) (fee_pos T (Nat.cast_nonneg R) xs)
    ((smooth_row hn hp hr (by positivity) T v ((law_delta i).pass u)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num))))
  exact (mul_le_mul_of_nonneg_left
    (le_sup' (fun i => tv around (pass u (delta i))) (mem_univ i))
    (Nat.cast_nonneg k)).trans hw

end
end RingGap.Sharp
