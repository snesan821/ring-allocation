import TailStep

namespace RingGap
noncomputable section
open Real

structure Long (n H M : ℕ) : Prop where
  len : M ≤ H
  debit : (M:ℝ)^2 ≤ H
  edge : (M:ℝ)^2*(2*n^2) ≤ H

theorem Long.mono {n H M m : ℕ} (h : Long n H M) (hm : m ≤ M) : Long n H m := by
  have h' : (m:ℝ)^2 ≤ (M:ℝ)^2 := by gcongr
  exact ⟨hm.trans h.len, h'.trans h.debit,
    (mul_le_mul_of_nonneg_right h' (by positivity)).trans h.edge⟩

theorem Long.small {n H M : ℕ} [NeZero H] (h : Long n H M) {K : ℝ}
    (hk : 0 ≤ K) (hm : K ≤ M) {j : ℕ} (hj : j ≤ M) :
    K * ((j:ℝ)*(2*n^2)/H) ≤ 1 := by
  have hp := NeZero.pos H
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,← mul_assoc]
  have h' := mul_le_mul hm (Nat.cast_le.mpr hj) (Nat.cast_nonneg j) (hk.trans hm)
  rw [← sq] at h'
  exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans h.edge

theorem tail_scale {N K L A m : ℝ} (hn : 1 ≤ N) (hm : 0 ≤ m)
    (hl : 1 ≤ L) (ha : 10^32*L ≤ A) (hs : N*K^2 ≤ 33554432*m) :
    K * (80003 * sqrt (262145*N*A*L) * sqrt m) ≤ m*A/128 := by
  have hp : 0 < A := by linarith
  have hn' : 0 < N := by linarith
  have hl' : 0 < L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,div_pow,sq_sqrt (show 0 ≤ 262145*N*A*L by positivity),sq_sqrt hm]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ A*L*m by positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ m^2*A by positivity),
    show 0 ≤ m^2*A^2 by positivity]

theorem tail_count {N K : ℝ} (hn : 1 ≤ N) (hk : 67108864 ≤ K) :
    ∃ m : ℕ, K ≤ m ∧ 16777216*(m:ℝ) ≤ N*K^2 ∧ N*K^2 ≤ 33554432*(m:ℝ) := by
  let m := ⌊N*K^2/16777216⌋₊
  have hn' : 0 ≤ N := hn.trans' zero_le_one
  have hp : 0 ≤ N*K^2/16777216 := by positivity
  have h1 := Nat.floor_le hp
  have h2 := Nat.lt_floor_add_one (N*K^2/16777216)
  have h3 := mul_le_mul_of_nonneg_right hn (sq_nonneg K)
  have h4 := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ K by linarith)
  have hm : K ≤ (m:ℝ) := by unfold m; linarith only [h2,h3,h4,hk]
  exact ⟨m,hm,by unfold m; linarith,by unfold m at *; linarith⟩

theorem absorb_tail {N K A m δ S p q : ℝ}
    (hn : 1 ≤ N) (hk : 0 < K) (ha : 1024 ≤ A) (hm : K ≤ m)
    (hd : K*δ ≤ 1) (hs : K*S ≤ m*A/128)
    (h : (2*m)*(p/4) ≤ q + (2*m)*δ + (2*m)*(N*A/K/128))
    (hq : q/(2*N) ≤ 2*(1+S)) : 2*K*p ≤ N*A/2 := by
  have hn' : 0 < N := by linarith
  have hm' := hk.trans_le hm
  rw [div_le_iff₀ (by positivity)] at hq
  have h1 := mul_le_mul_of_nonneg_left h hk.le
  have he : K*(2*m*(N*A/K/128)) = m*N*A/64 := by field_simp; ring
  rw [mul_add,mul_add,he] at h1
  apply le_of_mul_le_mul_left _ hm'
  linarith only [h1,mul_le_mul_of_nonneg_left hq hk.le,mul_le_mul_of_nonneg_left hs hn'.le,
    mul_le_mul_of_nonneg_right hd hm'.le,mul_le_mul_of_nonneg_left hm hn'.le,
    mul_le_mul_of_nonneg_left hn hm'.le,mul_le_mul_of_nonneg_left ha (mul_pos hm' hn').le,hm']

end
end RingGap
