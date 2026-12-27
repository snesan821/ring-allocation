import LowBlock
import Mirror
namespace RingGap.Fit
noncomputable section
open Finset
open scoped Fin.NatCast
variable {n H : ℕ} [NeZero n] [NeZero H]

theorem vol_turn (u i : Fin n) (r : ℕ) (x : State n) :
    vol i r (turn u x) = vol (i+u) r x := by
  refine sum_congr rfl fun k _ => ?_
  have e : site i k + u = site (i+u) k := by unfold site; ac_rfl
  have f : site i k + 1 + u = site (i+u) k + 1 := by rw [← e]; ac_rfl
  simp only [slope,load,turn,e,f]

theorem vol_mirror (u i : Fin n) (r : ℕ) (x : State n) (f : ℝ → ℝ) :
    ∑ k ∈ range r, f (slope (site i k) (mirror u x)) =
      ∑ k ∈ range r, f (-slope (site (u-site i r) k) x) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hr := mem_range.mp hk
  have add : (((r-1-k:ℕ):Fin n) + (k:Fin n)) + 1 = (r:Fin n) := by
    rw [← Nat.cast_add,← Nat.cast_one (R := Fin n),← Nat.cast_add]
    congr 1
    omega
  have he : u - (site i (r-1-k)+1) = site (u-site i r) k := by
    unfold site
    rw [← add]; abel
  have hf : u - site i (r-1-k) = site (u-site i r) k + 1 := by rw [← he]; abel
  simp only [slope,load,mirror,he,hf,neg_sub]

theorem reflected (i : Fin n) (r : ℕ) (x : State n) :
    vol i r x = down i r x + down i r (mirror (i+site i r) x) := by
  unfold down
  rw [vol_mirror _ _ _ _ (fun z => max z 0),add_sub_cancel_right,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by
    rw [abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith

theorem flipped_next (i : Fin n) (r : ℕ) (x : State n) :
    vol (i-(r:Fin n)) r (mirror (i+site i r) x) = vol (site i r) r x := by
  unfold vol
  rw [vol_mirror _ _ _ _ (fun z => |z|)]
  have he : i+site i r - site (i-(r:Fin n)) r = site i r := by unfold site; abel
  simp only [he,abs_neg]

theorem start_mirror (u : Fin n) (f : State n → ℝ) :
    start H n (fun x => f (mirror u x)) = start H n f := by
  rw [start_eq,start_eq]
  simp only [← mirror_chain, show mirror u (0 : State n) = 0 from rfl]

theorem heavy_at (i : Fin n) (r : ℕ) (K : ℝ) :
    start H n (heavy i r K) = start H n (heavy 0 r K) := by
  rw [← start_rotate (H := H) i (heavy 0 r K)]
  simp only [heavy,vol_turn,zero_add]
  rfl

theorem wide_cost (i : Fin n) (r : ℕ) (a : ℝ) :
    start H n (wide i r a) ≤ 7 * start H n (heavy 0 r (r*a/64)) := by
  let L := r*a/64
  have aux (m : ℕ) (x : State n) :
      vol i (m*r) x = ∑ k ∈ range m, vol (site i (k*r)) r x := by
    induction m with
    | zero => simp [vol]
    | succ m ih => rw [Nat.succ_mul,vol_add,ih,sum_range_succ]
  have each (x : State n) : wide i r a x ≤ ∑ k ∈ range 7, heavy (site i (k*r)) r L x := by
    have hp (k : ℕ) (_ : k ∈ range 7) := (heavy_unit (site i (k*r)) r L x).1
    unfold wide heavy
    split
    next h =>
      by_contra! hh
      have lt (k : ℕ) (hk : k ∈ range 7) : vol (site i (k*r)) r x < L := by
        by_contra! he
        have ht := (single_le_sum hp hk).trans_lt hh
        simp [heavy,he] at ht
      have ht := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by decide : 7 ≠ 0)) lt
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,← aux] at ht
      unfold L at ht
      linarith only [ht,h,show 0 ≤ vol i (7*r) x from (down_pos _ _ _).trans (down_vol _ _ _)]
    exact sum_nonneg hp
  have ht := (start H n).mono each
  simpa only [Avg.sum,heavy_at,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using ht

end
end RingGap.Fit
