import Credit

namespace RingGap
noncomputable section
open Finset
variable {n : ℕ} [NeZero n]
abbrev Row (n : ℕ) := Mark n → ℝ

structure Law (f : Row n) : Prop where
  pos : ∀ i, 0 ≤ f i
  mass : ∑ i, f i = 1

theorem Law.step {f : Row n} (h : Law f) (x : State n) : Law (proj (pick x) f) :=
  ⟨proj_nonneg _ _ h.pos, (sum_proj _ _).trans h.mass⟩

def pass : List (State n) → Row n → Row n
  | [], f => f
  | x :: xs, f => pass xs (proj (pick x) f)

theorem pass_append (xs ys : List (State n)) (f : Row n) :
    pass (xs ++ ys) f = pass ys (pass xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem Law.pass {f : Row n} (h : Law f) (xs : List (State n)) : Law (RingGap.pass xs f) := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact ih (h.step x)

theorem pass_dual (xs : List (State n)) (f g : Row n) :
    ∑ i, pass xs f i * g i = ∑ i, f i * pass xs.reverse g i := by
  induction xs generalizing f with
  | nil => simp [pass]
  | cons x xs ih =>
    rw [pass, ih, proj_dual, List.reverse_cons, pass_append]
    rfl

def idle : List (State n) → Row n → ℝ
  | [], _ => 0
  | x :: xs, a => ∑ i, (a i + 1) + idle xs (age x a)

def toll (L b : ℝ) (Z : Row n → Row n) : List (State n) → Row n → Row n → ℝ
  | [], _, _ => 0
  | x :: xs, f, a => (∑ i, (128*Z f i + L/b*diff around f i) * (a i + 1)) +
    toll L b Z xs (proj (pick x) f) (age x a)

theorem age_nonneg {a : Row n} (ha : ∀ i, 0 ≤ a i) (x : State n) (i : Mark n) :
    0 ≤ age x a i := by
  unfold age older
  split <;> linarith [ha i]

theorem product_aux (hn : 3 ≤ n) {L b : ℝ} (hl : 0 ≤ L) (hb : 0 < b)
    (u : ℝ) (M : Row n → ℝ) (Z : Row n → Row n)
    (mono : ∀ x f, M (proj (pick x) f) ≤ M f)
    (unit : ∀ f, Law f → ∀ i, 0 ≤ Z f i ∧ Z f i ≤ 1)
    (control : ∀ f, Law f → M f ≤ ∑ i, Z f i * diff around f i)
    (xs : List (State n)) (f a w : Row n) (hf : Law f)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ b+1) :
    M (pass xs f) ≤ M f ∧
    L * xs.length * M (pass xs f) ≤ credit L b u f w + toll L b Z xs f a := by
  induction xs generalizing f a w with
  | nil => simpa [pass,toll] using credit_nonneg L b u f w hl hb
  | cons x xs ih =>
    have hw' (i : Mark n) := (carry_bounds (hit around (pick x) i)
      (ha i) (hw i).1 (hw i).2.1 (hw i).2.2 (unit f hf i).1 (unit f hf i).2 hb).2
    obtain ⟨hm,ht⟩ := ih _ _ (nextW x b w (Z f) a) (hf.step x) (age_nonneg ha x) hw'
    have h := spend x L b u f w (Z f) a hn hl hb ha hw (unit f hf)
    refine ⟨hm.trans (mono x f), ?_⟩
    rw [pass, List.length_cons, Nat.cast_succ, toll]
    linarith only [ht,h,mul_le_mul_of_nonneg_left
      (hm.trans ((mono x f).trans (control f hf))) hl]

theorem product (hn : 3 ≤ n) {L b : ℝ} (hl : 0 ≤ L) (hb : 0 < b)
    (u : ℝ) (M : Row n → ℝ) (Z : Row n → Row n)
    (mono : ∀ x f, M (proj (pick x) f) ≤ M f)
    (unit : ∀ f, Law f → ∀ i, 0 ≤ Z f i ∧ Z f i ≤ 1)
    (control : ∀ f, Law f → M f ≤ ∑ i, Z f i * diff around f i)
    (xs : List (State n)) (f : Row n) (hf : Law f) :
    L * xs.length * M (pass xs f) ≤
    L*(b+1)*tv around f + L^2/64 * energy u f + toll L b Z xs f 0 := by
  have h := (product_aux hn hl hb u M Z mono unit control xs f 0 0 hf
    (fun _ => le_rfl) (fun _ => ⟨le_rfl,le_rfl,by simp; linarith⟩)).2
  simpa [credit,pot] using h

theorem columns {J : Type} [Fintype J] (xs : List (State n)) (F : J → Row n)
    (h : ∀ i, ∑ j, F j i = 1) (i : Mark n) : ∑ j, pass xs (F j) i = 1 := by
  induction xs generalizing F with
  | nil => exact h i
  | cons x xs ih => exact ih _ (sum_proj_rows (pick x) F h)

theorem toll_sum {J : Type} [Fintype J] (L b R : ℝ) (hl : 0 ≤ L) (hb : 0 < b)
    (Z : Row n → Row n) (hz : ∀ G : J → Row n, (∀ i, ∑ j, G j i = 1) →
      ∀ i, ∑ j, Z (G j) i ≤ R)
    (xs : List (State n)) (a : Row n) (ha : ∀ i, 0 ≤ a i)
    (F : J → Row n) (hf : ∀ j, Law (F j)) (h : ∀ i, ∑ j, F j i = 1) :
    ∑ j, toll L b Z xs (F j) a ≤ (128*R + 2*(L/b))*idle xs a := by
  induction xs generalizing a F with
  | nil => simp [toll,idle]
  | cons x xs ih =>
    simp only [toll]
    rw [idle,sum_add_distrib,mul_add]
    refine add_le_add ?_ (ih _ (age_nonneg ha x) _ (fun j => (hf j).step x)
      (sum_proj_rows (pick x) F h))
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
    apply mul_le_mul_of_nonneg_right _ (by linarith [ha i])
    have hd : ∑ j, diff around (F j) i ≤ 2 := by
      calc
        _ ≤ ∑ j, (F j (around i) + F j i) := sum_le_sum fun j _ => by
          unfold diff
          simpa [abs_of_nonneg ((hf j).pos _)] using abs_sub (F j (around i)) (F j i)
        _ = 2 := by rw [sum_add_distrib,h,h]; norm_num
    linarith only [hz F h i, mul_le_mul_of_nonneg_left hd (div_nonneg hl hb.le)]

end
end RingGap
