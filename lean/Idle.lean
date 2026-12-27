import Maximum

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]

theorem idle_mono (xs : List (State n)) (a b : Row n) (h : ∀ i, a i ≤ b i) :
    idle xs a ≤ idle xs b := by
  induction xs generalizing a b with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [idle,idle]
    refine add_le_add (sum_le_sum (fun i _ => add_le_add (h i) le_rfl)) (ih _ _ ?_)
    intro i
    unfold age older
    split <;> linarith [h i]

theorem idle_size (xs : List (State n)) (a : Row n) (h : ∀ i, 0 ≤ a i) :
    (2*n:ℝ)*xs.length ≤ idle xs a := by
  induction xs generalizing a with
  | nil => simp [idle]
  | cons x xs ih =>
    rw [idle,List.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm]
    refine add_le_add ?_ (ih _ (age_nonneg h x))
    have ht := sum_le_sum (s := univ) fun i _ => (show 1 ≤ a i + 1 by linarith [h i])
    simpa [mul_comm] using ht

theorem idle_join (xs ys : List (State n)) (a : Row n) (h : ∀ i, 0 ≤ a i) :
    idle xs a + idle ys 0 ≤ idle (xs ++ ys) a := by
  induction xs generalizing a with
  | nil => simpa [idle] using idle_mono ys 0 a h
  | cons x xs ih =>
    rw [List.cons_append,idle,idle,add_assoc]
    exact add_le_add le_rfl (ih _ (age_nonneg h x))

theorem idle_pos (xs : List (State n)) : 0 ≤ idle xs 0 :=
  le_trans (by positivity) (idle_size xs 0 fun _ => le_rfl)

theorem worst_nonneg (xs : List (State n)) : 0 ≤ worst xs := by
  exact le_trans (sum_nonneg fun _ _ => abs_nonneg _)
    (le_sup' (fun i => tv around (pass xs (delta i))) (mem_univ (0,false)))

omit [NeZero n] in
theorem halves (xs : List (State n)) (h : 2 ≤ xs.length) :
    ∃ u v, xs = u ++ v ∧ u.length < xs.length ∧
    u.length ≤ v.length ∧ v.length ≤ u.length + 1 ∧ 1 ≤ u.length := by
  refine ⟨xs.take (xs.length/2), xs.drop (xs.length/2), (List.take_append_drop _ _).symm, ?_⟩
  rw [List.length_take,List.length_drop]
  omega

theorem reverse_decay (hn : 3 ≤ n) (xs : List (State n)) :
    (xs.length:ℝ)^2 * worst xs ≤ 1024 * idle xs 0 := by
  induction xs using WellFounded.induction (measure (fun l : List (State n) => l.length)).wf with
  | h xs ih =>
    by_cases h : xs.length < 128
    · have ha : (xs.length:ℝ) < 128 := by exact_mod_cast h
      have hb : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hc := idle_size xs 0 fun _ => le_rfl
      have hd : 0 ≤ (xs.length:ℝ) := by positivity
      linarith only [mul_le_mul_of_nonneg_left (worst_bound xs) (sq_nonneg (xs.length:ℝ)),
        mul_le_mul_of_nonneg_left ha.le hd, mul_le_mul_of_nonneg_right hb hd,hc,hd]
    obtain ⟨u,v,rfl,lt,hu,hv,hp⟩ := halves xs (by omega)
    have h1 := ih u lt
    rw [List.length_append] at h ⊢
    rw [Nat.cast_add]
    have ha : (u.length:ℝ) ≤ v.length := by exact_mod_cast hu
    have hb : (v.length:ℝ) ≤ 2*u.length := by exact_mod_cast (show v.length ≤ 2*u.length by omega)
    have hc : (64:ℝ) ≤ v.length := by exact_mod_cast (show 64 ≤ v.length by omega)
    have hd : ((u.length:ℝ) + v.length)^2 ≤ 4*(v.length:ℝ)^2 := by
      nlinarith [show 0 ≤ (u.length:ℝ) by positivity]
    have he : (v.length:ℝ)^2 ≤ 4*(u.length:ℝ)^2 := by
      nlinarith [show 0 ≤ (v.length:ℝ) by positivity]
    linarith only [mul_le_mul_of_nonneg_right hd (worst_nonneg (u++v)),
      worst_step hn u v _ rfl hc,mul_le_mul_of_nonneg_right he (worst_nonneg u),h1,
      idle_join u v 0 (fun _ => le_rfl)]

end
end RingGap
