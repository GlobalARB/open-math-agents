import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Counting words by their last repeated letter
A repeat occurs when consecutive letters are equal. The Boolean relation R is
the set of allowed ordered pairs of successive repeat values. A recurrence for
the counts of continuations after a repeated symbol reduces q(q+1) memory states to q
second-order recurrences and a scalar total. For Hardin's A269494, evaluating
the resulting certificate proves all seven recorded empirical column recurrences.
The finite-state history follows Robert Israel's 2019 method for the related A269605.
-/
namespace Hardin.RepeatWalks

variable {q : ℕ}
abbrev Letter (q : ℕ) := Fin q

def allowed (R : Letter q → Letter q → Bool) (prev : Option (Letter q)) (x : Letter q) : Bool :=
  prev.elim true (fun y => R y x)

/-- Continue after the last letter x, remembering the most recent repeat value. -/
def valid (R : Letter q → Letter q → Bool) (prev : Option (Letter q)) (x : Letter q) :
    {n : ℕ} → (Fin n → Letter q) → Bool
  | 0, _ => true
  | n + 1, w =>
    if w 0 = x then allowed R prev x && valid R (some x) x (fun i : Fin n => w i.succ)
    else valid R prev (w 0) (fun i : Fin n => w i.succ)

def completions (R : Letter q → Letter q → Bool) (n : ℕ) (p : Option (Letter q)) (x : Letter q) : ℤ :=
  ∑ w : Fin n → Letter q, if valid R p x w then 1 else 0

def total (R : Letter q → Letter q → Bool) (n : ℕ) (p : Option (Letter q)) : ℤ :=
  ∑ x : Letter q, completions R n p x

/-- Number of legal nonempty words of length n+1. The first letter has no previous repeat. -/
def words (R : Letter q → Letter q → Bool) (n : ℕ) : ℤ := total R n none

def diagonal (R : Letter q → Letter q → Bool) (n : ℕ) (x : Letter q) : ℤ :=
  completions R n (some x) x

private theorem extend (R : Letter q → Letter q → Bool) (n : ℕ) (p : Option (Letter q)) (x : Letter q) :
    completions R (n+1) p x =
      total R n p - completions R n p x + if allowed R p x then diagonal R n x else 0 := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Letter q)
  let f := fun w : Fin (n+1) → Letter q => if valid R p x w then (1 : ℤ) else 0
  have split : completions R (n+1) p x = ∑ y : Letter q, ∑ w : Fin n → Letter q, f (Fin.cons y w) := by
    calc
      _ = ∑ z : Letter q × (Fin n → Letter q), f (e z) := (e.sum_comp f).symm
      _ = _ := Fintype.sum_prod_type _
  rw [split, ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  have other : ∀ y : Letter q, y ≠ x → (∑ w : Fin n → Letter q, f (Fin.cons y w)) = completions R n p y := by
    intro y hy
    simp [completions, f, valid, hy]
  rw [Finset.sum_congr rfl (fun y hy => other y (Finset.ne_of_mem_erase hy))]
  have same : (∑ w : Fin n → Letter q, f (Fin.cons x w)) = if allowed R p x then diagonal R n x else 0 := by
    cases h : allowed R p x <;> simp [h, f, valid, diagonal, completions]
  rw [same]
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  ring

private theorem sum_extend (R : Letter q → Letter q → Bool) (n : ℕ) (p : Option (Letter q)) :
    total R (n+1) p = ((q : ℤ)-1)*total R n p +
      ∑ x : Letter q, if allowed R p x then diagonal R n x else 0 := by
  unfold total at *
  simp_rw [extend]
  simp only [total, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For every allowed relation containing its diagonal, q second-order
recurrences suffice for the q(q+1) possible memory states. -/
theorem diagonal_recurrence (R : Letter q → Letter q → Bool) (loops : ∀ x, R x x = true)
    (n : ℕ) (x : Letter q) :
    diagonal R (n+2) x = ((q : ℤ)-1) * diagonal R (n+1) x +
      ∑ y : Letter q, if R x y then diagonal R n y else 0 := by
  have h (k : ℕ) : diagonal R (k+1) x = total R k (some x) := by
    unfold diagonal
    rw [extend]
    simp [allowed, loops, diagonal]
  rw [h (n+1), h n, sum_extend]
  rfl

theorem words_recurrence (R : Letter q → Letter q → Bool) (n : ℕ) :
    words R (n+1) = ((q : ℤ)-1)*words R n + ∑ x : Letter q, diagonal R n x := by
  simpa [words, allowed] using sum_extend R n none

/-- Finite linear combination of consecutive terms, with the constant coefficient first. -/
def mix (c : List ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  match c with
  | [] => 0
  | a :: cs => a * f n + mix cs f (n+1)

private theorem mix_add (c : List ℤ) (f g : ℕ → ℤ) (n : ℕ) :
    mix c (fun i => f i + g i) n = mix c f n + mix c g n := by
  induction c generalizing n with
  | nil => simp [mix]
  | cons a cs ih => simp only [mix, ih]; ring

private theorem mix_mul (c : List ℤ) (a : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    mix c (fun i => a * f i) n = a * mix c f n := by
  induction c generalizing n with
  | nil => simp [mix]
  | cons _ _ ih => simp only [mix, ih]; ring

private theorem mix_sum (c : List ℤ) (H : ℕ → Letter q → ℤ) (n : ℕ) :
    mix c (fun i => ∑ x, H i x) n = ∑ x, mix c (fun i => H i x) n := by
  induction c generalizing n with
  | nil => simp [mix]
  | cons _ _ ih => simp only [mix, ih, Finset.mul_sum, Finset.sum_add_distrib]

private theorem mix_shift (c : List ℤ) (f : ℕ → ℤ) (n k : ℕ) :
    mix c f (n+k) = mix c (fun i => f (i+k)) n := by
  induction c generalizing n with
  | nil => rfl
  | cons a cs ih => simp only [mix]; rw [show n+k+1 = n+1+k by omega, ih]

/-- To certify a column recurrence it suffices to test its residual on two
initial diagonal vectors and one initial total. -/
theorem recurrence_of_initial (R : Letter q → Letter q → Bool) (loops : ∀ x, R x x = true)
    (c : List ℤ) (w0 : mix c (words R) 0 = 0)
    (d0 : ∀ x, mix c (fun n => diagonal R n x) 0 = 0)
    (d1 : ∀ x, mix c (fun n => diagonal R n x) 1 = 0) (n : ℕ) : mix c (words R) n = 0 := by
  have diag : ∀ n x, mix c (fun k => diagonal R k x) n = 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact d0
    | one => exact d1
    | more n ih jh =>
      intro x
      rw [mix_shift, show (fun i => diagonal R (i+2) x) = _ from funext fun i => diagonal_recurrence R loops i x,
        mix_add, mix_mul, mix_sum, ← mix_shift c (fun k => diagonal R k x) n 1, jh, mul_zero, zero_add]
      apply Finset.sum_eq_zero
      intro y _
      cases h : R x y
      · have hz := mix_mul c 0 (fun i => diagonal R i y) n
        simpa [h] using hz
      · simpa [h] using ih y
  induction n with
  | zero => exact w0
  | succ n ih =>
    rw [mix_shift, show (fun i => words R (i+1)) = _ from funext (words_recurrence R),
      mix_add, mix_mul, mix_sum, ih, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun x _ => diag n x

/-- A computable vector state equivalent to the literal counts of words. -/
def compact (R : Letter q → Letter q → Bool) : ℕ → ℤ × (Letter q → ℤ) × (Letter q → ℤ)
  | 0 => (q, fun _ => 1, fun _ => q)
  | n+1 =>
    let (w, d, e) := compact R n
    (((q : ℤ)-1)*w + ∑ x, d x, e,
      fun x => ((q : ℤ)-1)*e x + ∑ y, if R x y then d y else 0)

private theorem compact_eq (R : Letter q → Letter q → Bool) (loops : ∀ x, R x x = true) (n : ℕ) :
    compact R n = (words R n, diagonal R n, diagonal R (n+1)) := by
  induction n with
  | zero =>
    have init (p : Option (Letter q)) (x : Letter q) : completions R 0 p x = 1 := by
      simp [completions, valid]
    have d1 (x : Letter q) : diagonal R 1 x = q := by
      change completions R (0+1) (some x) x = _
      rw [extend]; simp [total, diagonal, init, allowed, loops]
    simp [compact, words, total, init, show diagonal R 0 = fun _ => (1 : ℤ) from funext (fun x => init (some x) x), show diagonal R 1 = fun _ => (q : ℤ) from funext d1]
  | succ n ih =>
    rw [compact, ih, words_recurrence R n]
    simp only
    rw [show diagonal R (n+1+1) = _ from funext (diagonal_recurrence R loops n)]

/-- Coefficients of the published column recurrences, in increasing order of shift.
The final entry is the coefficient of the highest shift. -/
def columnCoefficients : ℕ → List ℤ
  | 2 => [1, 0, -2, 1]
  | 3 => [-4, -10, 4, 9, -6, 1]
  | 4 => [-3, -26, -9, 24, -9, 1]
  | 5 => [1, -20, -75, -24, 43, -12, 1]
  | 6 => [-15, 53, 605, 252, -425, 145, -20, 1]
  | 7 => [36, 210, -1800, -8202, -1872, 4976, -1992, 353, -30, 1]
  | 8 => [21, 487, -1169, -16356, -7266, 9950, -3234, 483, -35, 1]
  | _ => []

def pathRule (x y : Letter q) : Bool := decide (x.val + 1 ≠ y.val ∧ y.val + 1 ≠ x.val)

private theorem certified (R : Letter q → Letter q → Bool) (loops : ∀ x, R x x = true) (c : List ℤ)
    (hw : mix c (fun n => (compact R n).1) 0 = 0)
    (hd : ∀ x, mix c (fun n => (compact R n).2.1 x) 0 = 0)
    (he : ∀ x, mix c (fun n => (compact R n).2.2 x) 0 = 0) (n : ℕ) :
    mix c (words R) n = 0 := by
  apply recurrence_of_initial R loops c
  · simpa only [compact_eq R loops] using hw
  · simpa only [compact_eq R loops] using hd
  · intro x
    rw [show 1 = 0 + 1 by rfl, mix_shift]
    simpa only [compact_eq R loops] using he x

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- All seven empirical column recurrences in Hardin's A269494 hold at every
positive starting word length. The alphabet 0 through k has q=k+1 letters. -/
theorem hardin_columns (q : ℕ) (low : 2 ≤ q) (high : q ≤ 8) (n : ℕ) :
    mix (columnCoefficients q) (words (pathRule (q := q))) n = 0 := by
  apply certified pathRule (fun x => by simp [pathRule]) (columnCoefficients q)
  all_goals interval_cases q <;> decide +kernel

end Hardin.RepeatWalks
