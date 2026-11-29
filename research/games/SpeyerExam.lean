import Mathlib

/-!
# Speyer's multiple-choice game

David Speyer asked how an instructor can minimize disagreement between a student's
independent solution and the grade obtained after presenting a list of possible answers.
The solution applies to every binary-word length, number of choices, bit accuracy above
one half, and convention for resolving equal posterior probabilities.

* `main` gives the exact greatest lower bound of the grading-error probability.
* `signal_attainment` constructs an optimal strategy under a signal-preserving tie rule.
* `law_iff_mixed_strategy` identifies the joint-law representation with mixtures of
  truthful pure strategies.
* `channel_zero_formula` and `level_size` identify the biased-cube masses and their
  binomial multiplicities for evaluating the denominator of the formula.

Source: David E. Speyer, "Game theory of writing multiple choice tests" (2017),
https://mathoverflow.net/questions/260286/game-theory-of-writing-multiple-choice-tests .
Comment 642503 clarifies the independent-bit model. A related biased-cube majorization
appears in Maciej Skorski, "Learning Finite-Memory Binary Sources" (2026), Theorem 10,
https://arxiv.org/abs/2610.40845 .
-/

namespace SpeyerExam
open Finset
open scoped BigOperators

section Model
open scoped Classical
noncomputable section
/-- Binary strings, with the next bit represented by the injection into a sum. -/
abbrev Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Sum (Word n) (Word n)

instance wordFinite : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    letI := wordFinite n
    exact inferInstanceAs (Fintype (Sum (Word n) (Word n)))

def zero : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => Sum.inl (zero n)

def channel (p : ℝ) : (n : ℕ) → Word n → Word n → ℝ
  | 0, _, _ => 1
  | n+1, .inl x, .inl y | n+1, .inr x, .inr y => p * channel p n x y
  | n+1, .inr x, .inl y | n+1, .inl x, .inr y => (1-p) * channel p n x y

abbrev MenuWeight (n : ℕ) := Finset (Word n) → Word n → ℝ
abbrev Decoder (n : ℕ) := Finset (Word n) → Word n → Word n

/-- Joint law of the actual displayed unordered menu and the uniform true answer. -/
structure IsMenuLaw {n : ℕ} (a : ℕ) (w : MenuWeight n) : Prop where
  nonneg : ∀ C t, 0 ≤ w C t
  support : ∀ C t, t ∉ C → w C t = 0
  size : ∀ C, C.card ≠ a → ∀ t, w C t = 0
  uniform : ∀ t, ∑ C, w C t = (Fintype.card (Word n) : ℝ)⁻¹

def MenuMAP {n : ℕ} (p : ℝ) (w : MenuWeight n) (g : Decoder n) : Prop :=
  ∀ C s t, w C t * channel p n t s ≤ w C (g C s) * channel p n (g C s) s

def menuMass {n} (p : ℝ) (H : Finset (Word n)) : ℝ := ∑ t ∈ H, channel p n (zero n) t

def Heaviest {n} (p : ℝ) (H : Finset (Word n)) : Prop :=
  ∀ B : Finset (Word n), B.card = H.card → menuMass p B ≤ menuMass p H

/-- Joint probability that exactly one of the independently computed answer and the
submitted multiple-choice answer agrees with the truth. -/
def gradingError {n} (p : ℝ) (w : MenuWeight n) (g : Decoder n) : ℝ :=
  ∑ C, ∑ s, ∑ t, if (s = t ∧ g C s ≠ t) ∨ (s ≠ t ∧ g C s = t)
    then w C t * channel p n t s else 0

end
end Model

section Cube

def adjacent : (n : ℕ) → Word n → Word n → Prop
  | 0, _, _ => False
  | n+1, .inl x, .inl y | n+1, .inr x, .inr y => adjacent n x y
  | _+1, .inr x, .inl y | _+1, .inl x, .inr y => x = y

def Smooth (p : ℝ) (n : ℕ) (h : Word n → ℝ) : Prop :=
  ∀ x y, adjacent n x y → (1-p) * h x ≤ p * h y

theorem channel_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (n) (x y : Word n) :
    0 ≤ channel p n x y := by
  induction n with
  | zero => simp [channel]
  | succ n ih =>
    cases x <;> cases y <;> simp only [channel] <;> apply mul_nonneg _ (ih ..) <;> linarith

theorem channel_diag (p : ℝ) (n) (x : Word n) : channel p n x x = p ^ n := by
  induction n with
  | zero => simp [channel]
  | succ n ih => cases x <;> simp [channel, ih, pow_succ']

theorem channel_sum (p : ℝ) (n) (x : Word n) : ∑ y, channel p n x y = 1 := by
  induction n with
  | zero => change ∑ _ : Unit, (1:ℝ) = 1; simp
  | succ n ih =>
    change ∑ y : Word n ⊕ Word n, _ = _
    cases x <;> rw [Fintype.sum_sum_type] <;>
      simp only [channel, ← Finset.mul_sum, ih] <;> ring

private theorem scale_ratio (p c u v : ℝ) (hc : 0 ≤ c) (h : (1-p)*u ≤ p*v) :
    (1-p)*(c*u) ≤ p*(c*v) := by
  calc (1-p)*(c*u) = c*((1-p)*u) := by ring
       _ ≤ c*(p*v) := mul_le_mul_of_nonneg_left h hc
       _ = _ := by ring

private theorem compare_square {p v : ℝ} (hp : 1/2 ≤ p) (hv : 0 ≤ v) :
    (1-p)*((1-p)*v) ≤ p*(p*v) := by
  nlinarith [mul_nonneg hv (show 0 ≤ 2*p-1 by linarith)]

theorem channel_smooth {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1) (n) (t : Word n) :
    Smooth p n (channel p n t) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := by linarith
  induction n with
  | zero => intro x y he; exact he.elim
  | succ n ih =>
    intro x y he
    cases t <;> cases x <;> cases y <;> simp only [channel, adjacent] at he ⊢
    all_goals first
      | exact scale_ratio p p _ _ hp0 (ih _ _ _ he)
      | exact scale_ratio p (1-p) _ _ hq0 (ih _ _ _ he)
      | subst_vars; exact compare_square hp (channel_nonneg hp0 hq n _ _)
      | subst_vars; exact (le_of_eq (by ring))

private theorem sum_split {n} (s : Finset (Word (n+1))) (f : Word (n+1) → ℝ) :
    ∑ x ∈ s, f x = ∑ x ∈ s.toLeft, f (.inl x) + ∑ x ∈ s.toRight, f (.inr x) := by
  conv_lhs => rw [← s.toLeft_disjSum_toRight]
  exact Finset.sum_disjSum ..

/-- Any subset has a same-sized competitor under the independent biased-cube law
which receives at least as much mass as its share of any locally ratio-bounded law. -/
theorem cube_concentration {p : ℝ} (_hp : 1/2 ≤ p) (_hq : p ≤ 1) (n)
    (h : Word n → ℝ) (hn : ∀ x, 0 ≤ h x) (hs : Smooth p n h) (A : Finset (Word n)) :
    ∃ B : Finset (Word n), B.card = A.card ∧
      (∑ x ∈ A, h x) ≤ (∑ x, h x) * ∑ x ∈ B, channel p n (zero n) x := by
  classical
  induction n with
  | zero =>
    refine ⟨A, rfl, ?_⟩
    change (∑ x ∈ (A : Finset Unit), h x) ≤ (∑ x : Unit, h x) * ∑ _ ∈ A, (1:ℝ)
    by_cases hA : () ∈ A
    · have hh : A = {()} := by ext x; cases x; simp [hA]
      simp [hh]
    · have hh : A = ∅ := by ext x; cases x; simp [hA]
      simp [hh]
  | succ n ih =>
    let L := ∑ x : Word n, h (.inl x)
    let R := ∑ x : Word n, h (.inr x)
    have hl : (1-p) * L ≤ p * R := by
      dsimp [L, R]
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hs (.inl x) (.inr x) rfl
    have hr : (1-p) * R ≤ p * L := by
      dsimp [L, R]
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hs (.inr x) (.inl x) rfl
    obtain ⟨B, hB, hL⟩ := ih (fun x => h (.inl x)) (fun x => hn _) (fun x y he => hs _ _ he) A.toLeft
    obtain ⟨D, hD, hR⟩ := ih (fun x => h (.inr x)) (fun x => hn _) (fun x y he => hs _ _ he) A.toRight
    let X := ∑ x ∈ B, channel p n (zero n) x
    let Y := ∑ x ∈ D, channel p n (zero n) x
    change (∑ x ∈ _, _) ≤ L*X at hL
    change (∑ x ∈ _, _) ≤ R*Y at hR
    have hTotal : (∑ x : Word (n+1), h x) = L+R := Fintype.sum_sum_type _
    by_cases hxy : Y ≤ X
    · refine ⟨B.disjSum D, ?_, ?_⟩
      · rw [Finset.card_disjSum, hB, hD, Finset.card_toLeft_add_card_toRight]
      · rw [sum_split A h, hTotal, Finset.sum_disjSum]
        simp only [zero, channel, ← Finset.mul_sum]
        change _ ≤ (L+R)*(p*X + (1-p)*Y)
        nlinarith [mul_nonneg (show 0 ≤ p*(L+R)-L by linarith) (sub_nonneg.mpr hxy)]
    · refine ⟨D.disjSum B, ?_, ?_⟩
      · rw [Finset.card_disjSum, hD, hB, add_comm, Finset.card_toLeft_add_card_toRight]
      · rw [sum_split A h, hTotal, Finset.sum_disjSum]
        simp only [zero, channel, ← Finset.mul_sum]
        change _ ≤ (L+R)*(p*Y + (1-p)*X)
        nlinarith [mul_nonneg (show 0 ≤ p*(L+R)-R by linarith) (sub_nonneg.mpr (le_of_not_ge hxy))]

end Cube

section Layers

open scoped Classical

/-- Number of ones in the recursive binary word. -/
def ones : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n+1, .inl x => ones n x
  | n+1, .inr x => ones n x + 1

theorem ones_le (n) (x : Word n) : ones n x ≤ n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    cases x <;> simp only [ones] <;> have := ih ‹_› <;> omega

theorem channel_zero_formula (p : ℝ) (n) (x : Word n) :
    channel p n (zero n) x = p^(n-ones n x)*(1-p)^(ones n x) := by
  induction n with
  | zero => simp [channel, ones]
  | succ n ih =>
    cases x with
    | inl x =>
      have h : n+1-ones n x = (n-ones n x)+1 := by have := ones_le n x; omega
      simp only [zero, channel, ones, ih, h, pow_succ]; ring
    | inr x => simp [zero, channel, ones, ih, pow_succ]; ring

theorem level_size (n j : ℕ) : ∑ x : Word n, (if ones n x = j then 1 else 0 : ℕ) = n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [ones]
  | succ n ih =>
    rw [Fintype.sum_sum_type]
    cases j with
    | zero =>
      simp only [ones, Nat.succ_ne_zero, if_false, Finset.sum_const_zero, add_zero, Nat.choose_zero_right]
      exact (ih 0).trans (Nat.choose_zero_right _)
    | succ j =>
      simp only [ones, Nat.add_right_cancel_iff, Nat.choose_succ_succ]
      exact (congrArg₂ Nat.add (ih (j+1)) (ih j)).trans (Nat.add_comm ..)

end Layers

section Orbit

/-- Bitwise exclusive-or. -/
def xor : (n : ℕ) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, .inl x, .inl y | n+1, .inr x, .inr y => .inl (xor n x y)
  | n+1, .inl x, .inr y | n+1, .inr x, .inl y => .inr (xor n x y)

theorem xor_self_left (n) (z x : Word n) : xor n z (xor n z x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => cases z <;> cases x <;> simp [xor, ih]

theorem xor_comm (n) (z x : Word n) : xor n z x = xor n x z := by
  induction n with
  | zero => rfl
  | succ n ih => cases z <;> cases x <;> simp [xor, ih]

theorem xor_zero (n) (x : Word n) : xor n x (zero n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => cases x <;> simp [xor, zero, ih]

def translate (n) (z : Word n) : Word n ≃ Word n where
  toFun := xor n z
  invFun := xor n z
  left_inv := xor_self_left n z
  right_inv := xor_self_left n z

theorem translate_channel (p : ℝ) (n) (z x y : Word n) :
    channel p n (xor n z x) (xor n z y) = channel p n x y := by
  induction n with
  | zero => rfl
  | succ n ih => cases z <;> cases x <;> cases y <;> simp [xor, channel, ih]

theorem channel_center (p : ℝ) (n) (z x : Word n) :
    channel p n z x = channel p n (zero n) (xor n z x) := by
  rw [← translate_channel p n z (zero n) (xor n z x), xor_zero, xor_self_left]

theorem channel_le_diag {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1) (n) (x y : Word n) :
    channel p n x y ≤ p^n := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := by linarith
  induction n with
  | zero => simp [channel]
  | succ n ih =>
    cases x <;> cases y <;> simp only [channel, pow_succ']
    all_goals first
      | exact mul_le_mul_of_nonneg_left (ih ..) hp0
      | exact mul_le_mul (by linarith : 1-p ≤ p) (ih ..) (channel_nonneg hp0 hq ..) hp0

theorem channel_lt_diag {p : ℝ} (hp : 1/2 < p) (hq : p ≤ 1) (n) (x y : Word n)
    (hxy : x ≠ y) : channel p n x y < p^n := by
  have hp0 : 0 < p := by linarith
  induction n with
  | zero => cases x; cases y; contradiction
  | succ n ih =>
    cases x <;> cases y <;> simp only [channel, pow_succ']
    all_goals first
      | apply mul_lt_mul_of_pos_left (ih _ _ (fun h => hxy (congrArg _ h))) hp0
      | apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (channel_le_diag hp.le hq ..)
            (show 0 ≤ 1-p by linarith))
        exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hp0 _)

theorem word_card (n) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => change Fintype.card (Word n ⊕ Word n) = _; rw [Fintype.card_sum, ih, pow_succ]; omega

end Orbit

section Posterior

open scoped Classical

private theorem multiply_step {a b c p X Y Z P : ℝ}
    (hab : a*b ≤ p*c) (hxy : X*Y ≤ P*Z)
    (hn : 0 ≤ X*Y) (hpc : 0 ≤ p*c) :
    (a*X)*(b*Y) ≤ (p*P)*(c*Z) := by
  calc (a*X)*(b*Y) = (a*b)*(X*Y) := by ring
       _ ≤ (p*c)*(P*Z) := mul_le_mul hab hxy hn hpc
       _ = _ := by ring

/-- The two successive likelihoods are bounded by the direct likelihood times
the likelihood of observing an unchanged word. -/
theorem channel_triangle {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1) (n) (z x y : Word n) :
    channel p n z x * channel p n x y ≤ p^n * channel p n z y := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1-p := by linarith
  induction n with
  | zero => simp [channel]
  | succ n ih =>
    cases z <;> cases x <;> cases y <;> simp only [channel, pow_succ']
    all_goals
      exact multiply_step (by nlinarith) (ih ..)
        (mul_nonneg (channel_nonneg hp0 hq ..) (channel_nonneg hp0 hq ..)) (by positivity)

/-- A MAP response chooses a maximum joint weight under the observed list and signal. -/
def IsMAP {n : ℕ} (p : ℝ) (w : Word n → ℝ) (answer : Word n → Word n) : Prop :=
  ∀ s t, w t * channel p n t s ≤ w (answer s) * channel p n (answer s) s

/-- The posterior is intentionally left unnormalized, so this applies separately to
each offered list and the contributions can be added over all lists. -/
theorem posterior_lower {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1) (n)
    (A : Finset (Word n)) (w : Word n → ℝ) (hw : ∀ t, 0 ≤ w t)
    (answer : Word n → Word n) (hm : IsMAP p w answer) :
    ∃ B : Finset (Word n), B.card = A.card ∧
      p^n * (∑ t ∈ A, w t) ≤
        (∑ s, w (answer s) * channel p n (answer s) s) * ∑ s ∈ B, channel p n (zero n) s := by
  let f := fun s => w (answer s) * channel p n (answer s) s
  have hp0 : 0 ≤ p := by linarith
  have hf x : 0 ≤ f x := mul_nonneg (hw _) (channel_nonneg hp0 hq ..)
  have hs : Smooth p n f := by
    intro x y he
    calc (1-p)*f x = w (answer x) * ((1-p) * channel p n (answer x) x) := by dsimp [f]; ring
         _ ≤ w (answer x) * (p * channel p n (answer x) y) :=
           mul_le_mul_of_nonneg_left (channel_smooth hp hq n (answer x) x y he) (hw _)
         _ = p * (w (answer x) * channel p n (answer x) y) := by ring
         _ ≤ p * f y := mul_le_mul_of_nonneg_left (hm y (answer x)) hp0
  obtain ⟨B,hB,hBound⟩ := cube_concentration hp hq n f hf hs A
  refine ⟨B,hB, le_trans ?_ hBound⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  simpa only [channel_diag, mul_comm (w t)] using hm t t

/-- Concentrating the prior on a list in proportion to the masses of the
biased cube gives a matching upper bound for every decoding rule. -/
theorem posterior_upper {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1) (n)
    (A : Finset (Word n)) (z : Word n) (answer : Word n → Word n) :
    (∑ s, (if answer s ∈ A then channel p n z (answer s) else 0) *
        channel p n (answer s) s) ≤ p^n := by
  classical
  calc _ ≤ ∑ s, p^n * channel p n z s := by
         apply Finset.sum_le_sum
         intro s _
         split
         · exact channel_triangle hp hq n z (answer s) s
         · simpa only [zero_mul] using mul_nonneg (pow_nonneg (show 0 ≤ p by linarith) _)
             (channel_nonneg (by linarith) hq n z s)
       _ = _ := by rw [← Finset.mul_sum, channel_sum, mul_one]

end Posterior

section Tilt

open scoped Classical

/-- Unnormalized posterior weight for a fixed center, actual displayed list and perturbation. -/
noncomputable def tilted (p : ℝ) {n : ℕ} (z : Word n) (C : Finset (Word n)) (ε : ℝ)
    (t : Word n) : ℝ := if t ∈ C then channel p n z t + ε else 0

theorem tilted_nonneg {p ε : ℝ} {n : ℕ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (he : 0 ≤ ε) (z : Word n) (C : Finset (Word n)) (t : Word n) :
    0 ≤ tilted p z C ε t := by
  unfold tilted
  split
  · exact add_nonneg (channel_nonneg hp hq ..) he
  · rfl

theorem tilted_upper {p ε : ℝ} {n : ℕ} (hp : 1/2 ≤ p) (hq : p ≤ 1)
    (he : 0 ≤ ε) (z : Word n) (C : Finset (Word n)) (t s : Word n) :
    tilted p z C ε t * channel p n t s ≤ p^n * channel p n z s + ε*p^n := by
  have hp0 : 0 ≤ p := by linarith
  unfold tilted
  split
  · rw [add_mul]
    exact add_le_add (channel_triangle hp hq n z t s) (mul_le_mul_of_nonneg_left (channel_le_diag hp hq n t s) he)
  · rw [zero_mul]
    exact add_nonneg (mul_nonneg (pow_nonneg hp0 _) (channel_nonneg hp0 hq ..)) (mul_nonneg he (pow_nonneg hp0 _))

theorem tilted_strict {p ε : ℝ} {n : ℕ} (hp : 1/2 < p) (hq : p ≤ 1)
    (he : 0 < ε) (z : Word n) (C : Finset (Word n)) (t s : Word n)
    (hs : s ∈ C) (hne : t ≠ s) :
    tilted p z C ε t * channel p n t s < tilted p z C ε s * channel p n s s := by
  have hp0 : 0 < p := by linarith
  rw [tilted, tilted, if_pos hs, channel_diag]
  split
  · rw [add_mul, add_mul, mul_comm (channel p n z s)]
    exact add_lt_add_of_le_of_lt (channel_triangle hp.le hq n z t s)
      (mul_lt_mul_of_pos_left (channel_lt_diag hp hq n t s hne) he)
  · rw [zero_mul]
    exact mul_pos (add_pos_of_nonneg_of_pos (channel_nonneg hp0.le hq ..) he) (pow_pos hp0 _)

theorem tilted_diag {p ε : ℝ} {n : ℕ} (hp : 1/2 ≤ p) (hq : p ≤ 1)
    (he : 0 ≤ ε) (z : Word n) (C : Finset (Word n)) (t s : Word n) (hs : s ∈ C) :
    tilted p z C ε t * channel p n t s ≤ tilted p z C ε s * channel p n s s := by
  calc _ ≤ p^n * channel p n z s + ε*p^n := tilted_upper hp hq he z C t s
       _ = _ := by rw [tilted, if_pos hs, channel_diag]; ring

end Tilt

section Top

open scoped Classical

/-- The maximum over fixed-size lists is attained and positive, including p=1. -/
theorem exists_top {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (n a : ℕ)
    (ha : 1 ≤ a) (hb : a ≤ 2^n) :
    ∃ H : Finset (Word n), H.card = a ∧
      (∀ B : Finset (Word n), B.card = H.card →
        ∑ t ∈ B, channel p n (zero n) t ≤ ∑ t ∈ H, channel p n (zero n) t) ∧
      0 < ∑ t ∈ H, channel p n (zero n) t := by
  classical
  let U : Finset (Word n) := univ
  have hcard : a ≤ U.card := by simpa only [U, Finset.card_univ, word_card] using hb
  have ht : (Finset.powersetCard a U).Nonempty := Finset.powersetCard_nonempty.mpr hcard
  let f := fun (S : Finset (Word n)) => ∑ t ∈ S, channel p n (zero n) t
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image (Finset.powersetCard a U) f ht
  obtain ⟨_,hc⟩ := Finset.mem_powersetCard.mp hH
  have hall (S : Finset (Word n)) (hs : S.card = a) : f S ≤ f H :=
    hmax S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩)
  refine ⟨H,hc,fun B h => hall B (h.trans hc),?_⟩
  obtain ⟨V,hv,_,hva⟩ := Finset.exists_subsuperset_card_eq
    (s := {zero n}) (t := U) (Finset.subset_univ _) (by simpa using ha) hcard
  have hz : zero n ∈ V := hv (Finset.mem_singleton_self _)
  have hlo := Finset.single_le_sum
    (f := channel p n (zero n)) (fun t _ => channel_nonneg hp.le hq n _ t) hz
  rw [channel_diag] at hlo
  exact (lt_of_lt_of_le (pow_pos hp n) hlo).trans_le (hall V hva)

end Top

section Global

noncomputable section
local instance {n : ℕ} : DecidableEq (Word n) := Classical.decEq _

def gradeTerm {n} (p : ℝ) (w : Word n → ℝ) (g : Word n → Word n) (s : Word n) : ℝ :=
  if g s = s then 0 else w (g s) * channel p n (g s) s + w s * p^n

/-- The risk equals the joint probability of precisely one of the raw and graded answers being correct. -/
def gradeRisk {n} (p : ℝ) (w : MenuWeight n) (g : Decoder n) : ℝ :=
  ∑ C, ∑ s, gradeTerm p (w C) (g C) s

theorem gradeTerm_event {n} (p : ℝ) (w : Word n → ℝ) (g : Word n → Word n) (s : Word n) :
    (∑ t : Word n, if (s=t ∧ g s≠t) ∨ (s≠t ∧ g s=t) then w t*channel p n t s else 0) =
      gradeTerm p w g s := by
  classical
  by_cases h : g s = s
  · simp [gradeTerm,h]
  · have e (t : Word n) :
        (if (s=t ∧ g s≠t) ∨ (s≠t ∧ g s=t) then w t*channel p n t s else 0) =
          (if t=g s then w (g s)*channel p n (g s) s else 0) +
          (if t=s then w s*p^n else 0) := by
      by_cases ht : t=g s
      · subst t; simp [h,Ne.symm h]
      · by_cases hu : t=s
        · subst t; simp [h,Ne.symm h,channel_diag]
        · simp [ht,hu,Ne.symm ht,Ne.symm hu]
    simp_rw [e,Finset.sum_add_distrib]
    simp [gradeTerm,h]

theorem law_total {n a} {w : MenuWeight n} (hw : IsMenuLaw a w) :
    ∑ C, ∑ t, w C t = 1 := by
  rw [Finset.sum_comm]
  simp only [hw.uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn : 0 < Fintype.card (Word n) := Fintype.card_pos_iff.mpr ⟨zero n⟩
  field_simp

theorem score_lower {n a} {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1)
    {w : MenuWeight n} (hw : IsMenuLaw a w) {g : Decoder n} (hg : MenuMAP p w g)
    {H : Finset (Word n)} (hsize : H.card = a) (hmax : Heaviest p H) :
    p^n ≤ (∑ C, ∑ s, w C (g C s)*channel p n (g C s) s) * menuMass p H := by
  have each (C : Finset (Word n)) : p^n * (∑ t, w C t) ≤
      (∑ s, w C (g C s)*channel p n (g C s) s)*menuMass p H := by
    by_cases hca : C.card = a
    · obtain ⟨B,hB,h⟩ := posterior_lower hp hq n C (w C) (hw.nonneg C) (g C) (hg C)
      have he : ∑ t ∈ C, w C t = ∑ t, w C t :=
        Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => hw.support _ _ ht)
      rw [he] at h
      apply h.trans
      exact mul_le_mul_of_nonneg_left (hmax B (hB.trans (hca.trans hsize.symm)))
        (Finset.sum_nonneg fun s _ => mul_nonneg (hw.nonneg ..) (channel_nonneg (by linarith) hq ..))
    · simp [hw.size C hca]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => each C)
  simpa only [← Finset.mul_sum,← Finset.sum_mul,law_total hw,mul_one] using hh

/-- No instructor improves on the formula, for every tie-breaking convention. -/
theorem grading_lower {n a} {p : ℝ} (hp : 1/2 ≤ p) (hq : p ≤ 1)
    {w : MenuWeight n} (hw : IsMenuLaw a w) {g : Decoder n} (hg : MenuMAP p w g)
    {H : Finset (Word n)} (hsize : H.card = a) (hmax : Heaviest p H) (hm : 0 < menuMass p H) :
    p^n/menuMass p H - p^n ≤ gradeRisk p w g := by
  have h0 : 0 ≤ p := by linarith
  have each (C : Finset (Word n)) (s : Word n) : w C (g C s)*channel p n (g C s) s -
      w C s*p^n ≤ gradeTerm p (w C) (g C) s := by
    by_cases h : g C s=s
    · simp [gradeTerm,h,channel_diag]
    · simp only [gradeTerm,if_neg h]
      linarith [mul_nonneg (hw.nonneg C s) (pow_nonneg h0 n)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun C _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each C s))
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,law_total hw,one_mul] at hh
  have he := (div_le_iff₀ hm).mpr (score_lower hp hq hw hg hsize hmax)
  unfold gradeRisk
  linarith

end

end Global

section Aggregation

noncomputable section
local instance {n : ℕ} : DecidableEq (Word n) := Classical.decEq _

def offered {n} (H : Finset (Word n)) (z : Word n) := H.map (translate n z).toEmbedding

def orbitRaw {n} (p : ℝ) (H : Finset (Word n)) (ε : ℝ) (C : Finset (Word n)) (t : Word n) : ℝ :=
  ∑ z : Word n, if offered H z=C then tilted p z C ε t else 0

def orbitNorm {n} (p : ℝ) (H : Finset (Word n)) (ε : ℝ) : ℝ :=
  (Fintype.card (Word n):ℝ)*(menuMass p H + H.card*ε)

def orbitLaw {n} (p : ℝ) (H : Finset (Word n)) (ε : ℝ) : MenuWeight n :=
  fun C t => orbitRaw p H ε C t / orbitNorm p H ε

theorem orbitRaw_row {n} (p : ℝ) (H : Finset (Word n)) (ε : ℝ) (t : Word n) :
    ∑ C, orbitRaw p H ε C t = menuMass p H + H.card*ε := by
  classical
  unfold orbitRaw
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have each (z : Word n) : tilted p z (offered H z) ε t =
      (fun u => if u∈H then channel p n (zero n) u+ε else 0) (translate n t z) := by
    simp only [tilted,offered,mem_map_equiv,channel_center p n z t]
    change (if xor n z t ∈ H then channel p n (zero n) (xor n z t) + ε else 0) = _
    rw [xor_comm n z t]
    rfl
  simp_rw [each]
  rw [(translate n t).sum_comp (fun u => if u∈H then channel p n (zero n) u+ε else 0)]
  simp [menuMass,Finset.sum_add_distrib]

theorem orbitNorm_pos {n} {p ε : ℝ} {H : Finset (Word n)} (hh : 0 < menuMass p H) (he : 0≤ε) :
    0<orbitNorm p H ε := by
  have hcard : 0 < (Fintype.card (Word n) : ℝ) := by
    rw [word_card]; positivity
  exact mul_pos hcard (add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg _) he))

theorem orbit_valid {n} {p ε : ℝ} (hp : 0≤p) (hq : p≤1) (H : Finset (Word n))
    (hm : 0 < menuMass p H) (he : 0≤ε) : IsMenuLaw H.card (orbitLaw p H ε) := by
  classical
  have hd := orbitNorm_pos hm he
  constructor
  · intro C t
    apply div_nonneg _ hd.le
    apply Finset.sum_nonneg
    intro z _
    split <;> first | exact tilted_nonneg hp hq he .. | exact le_rfl
  · intro C t ht
    simp [orbitLaw,orbitRaw,tilted,ht]
  · intro C hc t
    have hnone (z : Word n) : offered H z ≠ C := fun heq =>
      hc (by rw [← heq,offered,Finset.card_map])
    simp [orbitLaw,orbitRaw,hnone]
  · intro t
    simp only [orbitLaw,← Finset.sum_div,orbitRaw_row,orbitNorm]
    have ha : 0 < menuMass p H+H.card*ε := add_pos_of_pos_of_nonneg hm (mul_nonneg (Nat.cast_nonneg _) he)
    field_simp

theorem orbit_upper_score {n} {p ε : ℝ} (hp : 1/2≤p) (hq : p≤1) (he : 0≤ε)
    (H : Finset (Word n)) (hm : 0 < menuMass p H) (g : Decoder n) :
    (∑ C, ∑ s, orbitLaw p H ε C (g C s)*channel p n (g C s) s) ≤
      (p^n+(Fintype.card (Word n):ℝ)*(ε*p^n))/(menuMass p H+H.card*ε) := by
  classical
  let D := orbitNorm p H ε
  have hd : 0<D := orbitNorm_pos hm he
  let N : ℝ := Fintype.card (Word n)
  have hn : 0<N := by dsimp [N]; rw [word_card]; positivity
  let U (z : Word n) (C : Finset (Word n)) (s : Word n) :=
    if offered H z=C then p^n*channel p n z s+ε*p^n else 0
  have each (C : Finset (Word n)) (s : Word n) :
      orbitLaw p H ε C (g C s)*channel p n (g C s) s ≤ (∑ z, U z C s)/D := by
    rw [orbitLaw,div_mul_eq_mul_div,orbitRaw,Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ hd.le
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : offered H z=C
    · simpa [U,hz] using tilted_upper hp hq he z C (g C s) s
    · simp [U,hz]
  have sumU : (∑ C, ∑ s, ∑ z, U z C s) = N*(p^n+N*(ε*p^n)) := by
    calc
      _ = ∑ z : Word n, ∑ C, ∑ s, U z C s := by
        conv_lhs => arg 2; ext C; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = ∑ z : Word n, ∑ s, (p^n*channel p n z s+ε*p^n) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_comm]
        simp [U]
      _ = _ := by
        simp [Finset.sum_add_distrib,← Finset.mul_sum,channel_sum,N,mul_add]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun C _ => Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each C s))
  simp only [← Finset.sum_div,sumU] at hh
  apply hh.trans_eq
  change N*(p^n+N*(ε*p^n))/(N*(menuMass p H+H.card*ε))=_
  field_simp
  simp [N,mul_comm]

end

end Aggregation

section Value

noncomputable section
local instance {n : ℕ} : DecidableEq (Word n) := Classical.decEq _

def KeepsRaw {n} (w : MenuWeight n) (g : Decoder n) := ∀ C s, w C s ≠ 0 → g C s=s

theorem risk_eq_score_of_keeps {n a} (p : ℝ) {w : MenuWeight n} (hw : IsMenuLaw a w)
    (g : Decoder n) (hg : KeepsRaw w g) :
    gradeRisk p w g = (∑ C, ∑ s, w C (g C s)*channel p n (g C s) s)-p^n := by
  have each (C : Finset (Word n)) (s : Word n) : gradeTerm p (w C) (g C) s =
      w C (g C s)*channel p n (g C s) s-w C s*p^n := by
    by_cases h : g C s=s
    · simp [gradeTerm,h,channel_diag]
    · have hz : w C s=0 := Classical.byContradiction fun e => h (hg C s e)
      simp [gradeTerm,h,hz]
  simp only [gradeRisk,each,Finset.sum_sub_distrib,← Finset.sum_mul,law_total hw,one_mul]

theorem orbit_dominates {n} {p ε : ℝ} (hp : 1/2≤p) (hq : p≤1) (he : 0≤ε)
    (H : Finset (Word n)) (hm : 0 < menuMass p H) (C : Finset (Word n)) (t s : Word n) (hs : s∈C) :
    orbitLaw p H ε C t * channel p n t s ≤ orbitLaw p H ε C s * channel p n s s := by
  rw [orbitLaw,orbitLaw,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (orbitNorm_pos hm he).le
  simp only [orbitRaw,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : offered H z=C
  · simpa [hz] using tilted_diag hp hq he z C t s hs
  · simp [hz]

theorem orbit_keeps {n} {p ε : ℝ} (hp : 1/2<p) (hq : p≤1) (he : 0<ε)
    (H : Finset (Word n)) (hm : 0 < menuMass p H) (g : Decoder n)
    (hg : MenuMAP p (orbitLaw p H ε) g) : KeepsRaw (orbitLaw p H ε) g := by
  intro C s hs
  have hv := orbit_valid (show 0≤p by linarith) hq H hm he.le
  have hmem : s∈C := Classical.byContradiction fun h => hs (hv.support _ _ h)
  have hex : ∃z, offered H z=C := by
    by_contra! h
    simp [orbitLaw,orbitRaw,h] at hs
  by_contra hne
  have hl : orbitLaw p H ε C (g C s) * channel p n (g C s) s <
      orbitLaw p H ε C s * channel p n s s := by
    rw [orbitLaw,orbitLaw,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_lt_div_of_pos_right _ (orbitNorm_pos hm he.le)
    simp only [orbitRaw,Finset.sum_mul]
    apply Finset.sum_lt_sum
    · intro z _
      by_cases hz : offered H z=C
      · simpa [hz] using tilted_diag hp.le hq he.le z C (g C s) s hmem
      · simp [hz]
    · obtain ⟨z,hz⟩ := hex
      exact ⟨z,mem_univ _,by simpa [hz] using tilted_strict hp hq he z C (g C s) s hmem hne⟩
  exact (not_lt_of_ge (hg C s s)) hl

theorem orbit_near_optimum {n} {p : ℝ} (hp : 1/2<p) (hq : p≤1)
    (H : Finset (Word n)) (hm : 0 < menuMass p H) {τ : ℝ} (ht : 0<τ) :
    ∃ w : MenuWeight n, IsMenuLaw H.card w ∧ ∀ g : Decoder n, MenuMAP p w g →
      gradeRisk p w g < p^n/menuMass p H-p^n+τ := by
  let N : ℝ := Fintype.card (Word n)
  have hn : 0<N := by dsimp [N]; rw [word_card]; positivity
  have hp0 : 0<p := by linarith
  let ε := τ*menuMass p H/(N*p^n+1)
  have he : 0<ε := by dsimp [ε]; positivity
  have hv := orbit_valid hp0.le hq H hm he.le
  refine ⟨orbitLaw p H ε,hv,?_⟩
  intro g hg
  rw [risk_eq_score_of_keeps p hv g (orbit_keeps hp hq he H hm g hg)]
  have hu := orbit_upper_score hp.le hq he.le H hm g
  change _ ≤ (p^n+N*(ε*p^n))/(menuMass p H+H.card*ε) at hu
  have hh : (p^n+N*(ε*p^n))/(menuMass p H+H.card*ε) ≤
      (p^n+N*(ε*p^n))/menuMass p H :=
    div_le_div_of_nonneg_left (by positivity) hm (by have := mul_nonneg (Nat.cast_nonneg H.card (α:=ℝ)) he.le; linarith)
  have eq : ε*(N*p^n+1) = τ*menuMass p H := div_mul_cancel₀ _ (by positivity)
  have hs : (p^n+N*(ε*p^n))/menuMass p H < p^n/menuMass p H+τ := by
    apply (div_lt_iff₀ hm).mpr
    rw [add_mul,div_mul_cancel₀ _ hm.ne']
    nlinarith
  linarith

theorem game_value {n} {p : ℝ} (hp : 1/2<p) (hq : p≤1)
    (H : Finset (Word n)) (hmax : Heaviest p H) (hm : 0 < menuMass p H)
    (R : MenuWeight n → Decoder n) (hR : ∀ w, IsMenuLaw H.card w → MenuMAP p w (R w)) :
    IsGLB {x : ℝ | ∃w : MenuWeight n, IsMenuLaw H.card w ∧ x=gradeRisk p w (R w)}
      (p^n/menuMass p H - p^n) := by
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    exact grading_lower hp.le hq hw (hR w hw) rfl hmax hm
  · intro x hx
    by_contra! h
    obtain ⟨w,hw,hr⟩ := orbit_near_optimum hp hq H hm (τ:=x-(p^n/menuMass p H-p^n)) (by linarith)
    have hl := hx (show gradeRisk p w (R w)∈_ from ⟨w,hw,rfl⟩)
    have hu := hr (R w) (hR w hw)
    linarith

theorem signal_attainment {n} {p : ℝ} (hp : 1/2<p) (hq : p≤1)
    (H : Finset (Word n)) (hmax : Heaviest p H) (hm : 0 < menuMass p H) :
    ∃ (w : MenuWeight n) (g : Decoder n), IsMenuLaw H.card w ∧ MenuMAP p w g ∧
      (∀ C s, C.Nonempty → g C s ∈ C) ∧ KeepsRaw w g ∧
      gradeRisk p w g = p^n/menuMass p H - p^n := by
  classical
  let w := orbitLaw p H 0
  have hp0 : 0≤p := by linarith
  have hw : IsMenuLaw H.card w := orbit_valid hp0 hq H hm le_rfl
  have best (C : Finset (Word n)) (s : Word n) : ∃t, (C.Nonempty → t∈C) ∧
      ∀u, w C u*channel p n u s ≤ w C t*channel p n t s := by
    by_cases hc : C.Nonempty
    · obtain ⟨t,ht,hbest⟩ := C.exists_max_image (fun u => w C u*channel p n u s) hc
      refine ⟨t,fun _ => ht,?_⟩
      intro u
      by_cases hu : u∈C
      · exact hbest u hu
      · rw [hw.support _ _ hu,zero_mul]
        exact mul_nonneg (hw.nonneg ..) (channel_nonneg hp0 hq ..)
    · refine ⟨zero n,fun h => (hc h).elim,?_⟩
      intro u
      have he (v : Word n) := hw.support C v (fun hv => hc ⟨v,hv⟩)
      simp [he]
  choose f hf using best
  let g : Decoder n := fun C s => if s∈C then s else f C s
  have hg : MenuMAP p w g := by
    intro C s t
    by_cases hs : s∈C
    · simpa [w,g,hs] using orbit_dominates hp.le hq (ε:=0) le_rfl H hm C t s hs
    · simpa [g,hs] using (hf C s).2 t
  have hmemb (C : Finset (Word n)) (s : Word n) (hC : C.Nonempty) : g C s∈C := by
    by_cases hs : s∈C
    · simp [g,hs]
    · simpa [g,hs] using (hf C s).1 hC
  have hk : KeepsRaw w g := by
    intro C s hn
    have hs : s∈C := Classical.byContradiction fun x => hn (hw.support _ _ x)
    simp [g,hs]
  refine ⟨w,g,hw,hg,hmemb,hk,le_antisymm ?_ (grading_lower hp.le hq hw hg rfl hmax hm)⟩
  rw [risk_eq_score_of_keeps p hw g hk]
  apply sub_le_sub_right
  simpa [w] using orbit_upper_score hp.le hq (ε:=0) le_rfl H hm g

end

end Value

section PureEquiv

noncomputable section
local instance {n : ℕ} : DecidableEq (Word n) := Classical.decEq _

/-- Every displayed-menu law is implemented by a distribution on truthful pure
instructor strategies, with exactly its original joint truth/menu marginal. -/
theorem mixed_strategy_realization {n a} {w : MenuWeight n} (hw : IsMenuLaw a w) :
    ∃ π : (Word n → Finset (Word n)) → ℝ,
      (∀ f, 0 ≤ π f) ∧ (∑ f, π f) = 1 ∧
      (∀ f, π f ≠ 0 → ∀ t, t∈f t ∧ (f t).card=a) ∧
      ∀ t C, (∑ f, if f t=C then π f else 0)/(Fintype.card (Word n):ℝ) = w C t := by
  classical
  let N : ℝ := Fintype.card (Word n)
  have hn : 0<N := by dsimp [N]; rw [word_card]; positivity
  let row (t : Word n) (C : Finset (Word n)) := N*w C t
  have hr (t : Word n) : ∑ C, row t C = 1 := by
    dsimp [row]
    rw [← Finset.mul_sum,hw.uniform]
    change N*N⁻¹=1
    field_simp
  let π (f : Word n → Finset (Word n)) := ∏ t, row t (f t)
  refine ⟨π,?_,?_,?_,?_⟩
  · intro f
    exact Finset.prod_nonneg (fun t _ => mul_nonneg hn.le (hw.nonneg ..))
  · change ∑ f : Word n → Finset (Word n), ∏ t, row t (f t) = 1
    rw [← Fintype.prod_sum]
    simp [hr]
  · intro f hf t
    have h := (Finset.prod_ne_zero_iff.mp hf) t (mem_univ _)
    constructor
    · by_contra he
      exact h (by simp [row,hw.support _ _ he])
    · by_contra he
      exact h (by simp [row,hw.size _ he t])
  · intro t C
    let cut (u : Word n) (A : Finset (Word n)) :=
      if u=t then (if A=C then row u A else 0) else row u A
    have hc (f : Word n → Finset (Word n)) :
        (if f t=C then π f else 0) = ∏ u, cut u (f u) := by
      by_cases h : f t=C
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro u _
        by_cases he : u=t
        · subst u; simp [cut,h]
        · simp [cut,he]
      · rw [if_neg h]
        exact (Finset.prod_eq_zero (mem_univ t) (by simp [cut,h])).symm
    have hs (u : Word n) : ∑ A, cut u A = (if u=t then row t C else 1) := by
      by_cases he : u=t
      · subst u; simp [cut]
      · simp [cut,he,hr]
    simp_rw [hc]
    rw [← Fintype.prod_sum]
    simp only [hs]
    simp [row,N,hn.ne']

/-- A probability distribution on truthful pure strategies induces exactly the
row-normalized model, and conversely. -/
theorem law_iff_mixed_strategy {n a} (w : MenuWeight n) : IsMenuLaw a w ↔
    ∃ π : (Word n → Finset (Word n)) → ℝ,
      (∀ f, 0 ≤ π f) ∧ (∑ f, π f) = 1 ∧
      (∀ f, π f ≠ 0 → ∀ t, t∈f t ∧ (f t).card=a) ∧
      ∀ t C, (∑ f, if f t=C then π f else 0)/(Fintype.card (Word n):ℝ) = w C t := by
  refine ⟨mixed_strategy_realization,?_⟩
  rintro ⟨π,hp,ht,hleg,hm⟩
  constructor
  · intro C t
    rw [← hm]
    exact div_nonneg (Finset.sum_nonneg fun f _ => by split <;> first | exact hp f | exact le_rfl)
      (Nat.cast_nonneg _)
  · intro C t hmiss
    rw [← hm]
    have hzero (f : Word n → Finset (Word n)) : (if f t=C then π f else 0)=0 := by
      split
      next e =>
        by_contra h
        exact hmiss (e ▸ (hleg f h t).1)
      next => rfl
    simp [hzero]
  · intro C hc t
    rw [← hm]
    have hzero (f : Word n → Finset (Word n)) : (if f t=C then π f else 0)=0 := by
      split
      next e =>
        by_contra h
        exact hc (e ▸ (hleg f h t).2)
      next => rfl
    simp [hzero]
  · intro t
    simp_rw [← hm t]
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [ht]

end

end PureEquiv

/-- The denominator is the sum of the a largest masses of the independent biased
cube. They can be read in order of increasing Hamming weight, splitting a tied
layer when necessary. -/
theorem main :
    ∀ (n a : ℕ) (p : ℝ), 1 ≤ a → a ≤ 2^n → 1/2 < p → p ≤ 1 →
      ∃ H : Finset (Word n), H.card = a ∧ Heaviest p H ∧
        ∀ R : MenuWeight n → Decoder n,
          (∀ w, IsMenuLaw a w → MenuMAP p w (R w)) →
          IsGLB {x : ℝ | ∃ w : MenuWeight n, IsMenuLaw a w ∧ x = gradingError p w (R w)}
            (p^n / menuMass p H - p^n) := by
  classical
  intro n a p ha hb hp hq
  obtain ⟨H, hcard, hmax, hpos⟩ := exists_top (p := p) (by linarith) hq n a ha hb
  refine ⟨H, hcard, hmax, ?_⟩
  intro R hR
  subst a
  have he (w : MenuWeight n) : gradingError p w (R w) = gradeRisk p w (R w) := by
    unfold gradingError gradeRisk
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro s _
    refine Eq.trans ?_ (gradeTerm_event p (w C) (R w C) s)
    apply Finset.sum_congr rfl
    intro t _
    by_cases hh : (s = t ∧ R w C s ≠ t) ∨ (s ≠ t ∧ R w C s = t)
    · simp only [if_pos hh]
    · simp only [if_neg hh]
  simpa only [he] using game_value hp hq H hmax hpos R hR

end SpeyerExam
