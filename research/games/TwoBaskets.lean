import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Fin

/-!
# Jehn’s two-basket game

On each turn a fair independent bit selects a basket. After seeing it the player
puts one unused coin from 1 to n in that basket. At the end the player takes
the more valuable basket. The source asks which first coin is optimal. Here we
study the optimal expected reward. Source https://oeis.org/A391791.
-/

namespace TwoBaskets
noncomputable section
open Finset

abbrev Draws (n : ℕ) := Fin n → Bool

def sign (x : Bool) : ℝ := if x then 1 else -1

/-- The coin at time i has value one plus its index. Legality means each coin is
used exactly once along every draw sequence. Equal observed histories through i
must produce equal choices at i, even if the later draws differ. -/
structure Policy (n : ℕ) where
  coin : Draws n → Fin n → Fin n
  legal : ∀ x, Function.Bijective (coin x)
  online : ∀ x y i, (∀ j, j ≤ i → x j = y j) → coin x i = coin y i

def diff {n : ℕ} (P : Policy n) (x : Draws n) : ℝ :=
  ∑ i, sign (x i) * ((P.coin x i).val + (1:ℝ))

/-- The larger basket holds half the total plus half the absolute difference. -/
def payoff {n : ℕ} (P : Policy n) (x : Draws n) : ℝ :=
  ((n:ℝ)*(n+1)/2 + |diff P x|)/2

/-- The uniform average over all 2^n possible draw sequences. -/
def mean {n : ℕ} (f : Draws n → ℝ) : ℝ := (∑ x, f x) / 2^n
end
end TwoBaskets

/-! Finite expectation and orthogonality under the fair independent draw law. -/
namespace TwoBaskets.Upper
noncomputable section
open Finset
variable {n : ℕ}

theorem mean_mono {f g : Draws n → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_const (n : ℕ) (c : ℝ) : mean (fun _ : Draws n => c) = c := by
  simp only [mean, sum_const, card_univ, Draws, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem mean_add (f g : Draws n → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Draws n → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_scale (r : ℝ) (f : Draws n → ℝ) :
    mean (fun x => r * f x) = r * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_sum {α : Type*} (S : Finset α) (f : α → Draws n → ℝ) :
    mean (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

def flip (i : Fin n) : Draws n ≃ Draws n where
  toFun x j := if j=i then !(x j) else x j
  invFun x j := if j=i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

theorem single_orthogonal (f : Draws n → ℝ) (i : Fin n)
    (hf : ∀ x y : Draws n, (∀ j, j≠i → x j=y j) → f x=f y) :
    mean (fun x => f x * sign (x i)) = 0 := by
  have swap (x : Draws n) : f (flip i x) * sign (flip i x i) = -(f x * sign (x i)) := by
    rw [hf (flip i x) x (by intro j h; simp [flip,h])]
    simp only [flip,Equiv.coe_fn_mk,if_true]
    cases x i <;> simp [sign]
  have he := (flip i).sum_comp (fun x => f x * sign (x i))
  simp only [swap,sum_neg_distrib] at he
  have hz : ∑ x, f x * sign (x i) = 0 := by linarith
  simp [mean,hz]

theorem orthogonal (f : Draws n → ℝ) (S : Finset (Fin n))
    (hf : ∀ i ∈ S, ∀ x y : Draws n, (∀ j, j≠i → x j=y j) → f x=f y) :
    mean (fun x => f x * ∑ i ∈ S, sign (x i)) = 0 := by
  simp only [Finset.mul_sum]
  rw [mean_sum S (fun i x => f x * sign (x i))]
  exact sum_eq_zero (fun i hi => single_orthogonal f i (hf i hi))

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem second_moment (S : Finset (Fin n)) :
    mean (fun x : Draws n => (∑ i ∈ S, sign (x i))^2) = (S.card:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [mean]
  | @insert i S hi ih =>
    have h := single_orthogonal (fun x : Draws n => ∑ j ∈ S, sign (x j)) i (by
      intro x y h
      apply sum_congr rfl
      intro j hj
      rw [h j (by rintro rfl; contradiction)])
    have he (x : Draws n) : (∑ j ∈ insert i S, sign (x j))^2 =
        (∑ j ∈ S, sign (x j))^2 + 2*((∑ j ∈ S, sign (x j)) * sign (x i)) + 1 := by
      rw [sum_insert hi]
      linear_combination sign_sq (x i)
    simp only [he]
    rw [mean_add,mean_add,mean_scale,mean_const,ih,h,card_insert_of_notMem hi]
    push_cast
    ring

end
end TwoBaskets.Upper
