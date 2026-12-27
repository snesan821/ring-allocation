import Overshoot

namespace RingGap
noncomputable section

def coin : Avg Bool where
  eval f := (f true + f false)/2
  const _ := by ring
  add _ _ := by ring
  scale _ _ := by ring
  mono h := div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

def count : ℕ → Avg ℕ
  | 0 => Avg.point 0
  | k+1 => coin.bind fun b => (count k).map (fun j => if b then j else j+1)

theorem count_succ (k : ℕ) (f : ℕ → ℝ) :
    count (k+1) f = (count k f + count k (fun j => f (j+1)))/2 := rfl

theorem count_mono (k : ℕ) {f g : ℕ → ℝ} (h : ∀ i ≤ k, f i ≤ g i) :
    count k f ≤ count k g := by
  induction k generalizing f g with
  | zero => exact h _ le_rfl
  | succ k ih =>
    rw [count_succ,count_succ]
    exact div_le_div_of_nonneg_right (add_le_add
      (ih fun i hi => h i (by omega)) (ih fun i hi => h (i+1) (by omega))) (by norm_num)

theorem count_average {α : Type} (E : Avg α) (k : ℕ) (f : ℕ → α → ℝ) :
    E (fun a => count k fun i => f i a) = count k (fun i => E (f i)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [count_succ,div_eq_mul_inv,Avg.right,Avg.add]
    rw [ih f,ih (fun i => f (i+1))]

theorem count_sq (k : ℕ) :
    count k (fun i => (2*(i:ℝ)-k)^2) = k := by
  induction k with
  | zero =>
    change (2*((0:ℕ):ℝ)-((0:ℕ):ℝ))^2 = _
    norm_num
  | succ k ih =>
    rw [count_succ,← Avg.add]
    have he (i : ℕ) :
        (2*(i:ℝ)-((k+1:ℕ):ℝ))^2 + (2*((i+1:ℕ):ℝ)-((k+1:ℕ):ℝ))^2 =
        2*(2*(i:ℝ)-k)^2 + 2 := by push_cast; ring
    rw [(count k).eq he,Avg.add,Avg.scale,Avg.const,ih,Nat.cast_succ]
    ring

variable {n : ℕ} [NeZero n]

def slow (k : ℕ) (x : State n) := (count k).bind fun i => chain i x

theorem slow_eq (k : ℕ) (x : State n) (f : State n → ℝ) :
    slow k x f = count k fun i => chain i x f := rfl

theorem slow_succ (k : ℕ) (x : State n) (f : State n → ℝ) :
    slow (k+1) x f = (slow k x f + jobs n (fun a => slow k (update x a) f))/2 := by
  simp only [slow_eq,count_succ,chain_succ]
  rw [count_average (jobs n) k (fun i a => chain i (update x a) f)]

theorem slow_last (k : ℕ) (x : State n) (f : State n → ℝ) :
    slow (k+1) x f = slow k x (fun y => slow 1 y f) := by
  simp only [slow_eq,count_succ]
  change (_+_)/2 = count k (fun i => chain i x (fun y => (f y + chain 1 y f)/2))
  simp only [div_eq_mul_inv, Avg.right, Avg.add, ← compose]

def later (E : Avg (State n)) (k : ℕ) := E.bind (slow k)

theorem later_eq (E : Avg (State n)) (k : ℕ) (f : State n → ℝ) :
    later E k f = count k fun j => after E j f := count_average E k (fun i x => chain i x f)

theorem later_le (E : Avg (State n)) {k : ℕ} {f : State n → ℝ} {b : ℝ}
    (h : ∀ i ≤ k, after E i f ≤ b) : later E k f ≤ b := by
  rw [later_eq]
  exact (count_mono k h).trans_eq ((count k).const b)

theorem later_ge (E : Avg (State n)) {k : ℕ} {f : State n → ℝ} {b : ℝ}
    (h : ∀ i ≤ k, b ≤ after E i f) : b ≤ later E k f := by
  rw [later_eq]
  exact ((count k).const b).symm.trans_le (count_mono k h)

end
end RingGap
