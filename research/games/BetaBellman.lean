import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BetaGame
noncomputable section
open Real

/-- All-in value for initial wealth one. -/
def heads : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, a, b => (2*a/(a+b))*heads n (a+1) b

/-- Normalized value. Stopping means betting all available wealth on every remaining flip. -/
def ratio : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, a, b => max 1 ((ratio n (a+1) b + b/(a+n)*ratio n a (b+1))/2)

def value (n : ℕ) (a b : ℝ) := heads n a b * ratio n a b

theorem ratio_ge_one (n : ℕ) (a b : ℝ) : 1≤ratio n a b := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem heads_pos (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<heads n a b := by
  induction n generalizing a with
  | zero => simp [heads]
  | succ n ih =>
    rw [heads]
    exact mul_pos (by positivity) (ih (by positivity))

theorem heads_swap (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    heads n a (b+1) = a/(a+n)*heads n (a+1) b := by
  induction n generalizing a with
  | zero => simp [heads,ha.ne']
  | succ n ih =>
    simp only [heads]
    rw [ih (show 0<a+1 by positivity)]
    push_cast
    rw [show a+(b+1)=a+1+b by ring,show a+1+n=a+(n+1) by ring]
    field_simp

theorem ratio_mono (n : ℕ) {a a' b b' : ℝ} (ha : 0<a) (hb : 0<b)
    (haa : a≤a') (hbb : b'≤b) (hb' : 0<b') : ratio n a' b' ≤ ratio n a b := by
  induction n generalizing a a' b b' with
  | zero => exact le_rfl
  | succ n ih =>
    have hh := ih (show 0<a+1 by positivity) hb (add_le_add_left haa 1) hbb hb'
    have ht := ih ha (show 0<b+1 by positivity) haa (add_le_add_left hbb 1) (by positivity)
    have hc : b'/(a'+n) ≤ b/(a+n) := by gcongr
    rw [ratio,ratio]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (add_le_add hh
      (mul_le_mul hc ht (by linarith [ratio_ge_one n a' (b'+1)]) (by positivity))) (by norm_num))

theorem propagation (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ratio n (a+1) b ≤ ratio (n+1) a b ∧
    (1 < ratio (n+1) a b →
      ratio n (a+1) b < ratio (n+1) a b ∧ ratio (n+1) a b < b/(a+n)*ratio n a (b+1)) := by
  suffices h : 1<ratio n (a+1) b → ratio n (a+1) b < b/(a+n)*ratio n a (b+1) by
    simp only [ratio]
    rcases le_total ((ratio n (a+1) b+b/(a+n)*ratio n a (b+1))/2) 1 with h1|h1
    · rw [max_eq_left h1]
      refine ⟨?_,by intro h0; linarith⟩
      by_contra! hh
      linarith [h hh]
    rw [max_eq_right h1]
    by_cases hh : 1 < ratio n (a+1) b
    · exact ⟨by linarith [h hh],fun _ => ⟨by linarith [h hh],by linarith [h hh]⟩⟩
    exact ⟨by linarith,fun hp => ⟨by linarith,by linarith⟩⟩
  intro h
  cases n with
  | zero => exact False.elim ((lt_irrefl (1:ℝ)) h)
  | succ n =>
    have hh := (propagation n (show 0<a+1 by positivity) hb).2 h
    have ht := (propagation n ha (show 0<b+1 by positivity)).1
    rw [Nat.cast_succ,show a+(n+1)=a+1+n by ring]
    exact hh.2.trans_le (mul_le_mul_of_nonneg_left ht (by positivity))

theorem dynamic (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    value (n+1) a b = max (2*a/(a+b)*value n (a+1) b)
      ((a*value n (a+1) b+b*value n a (b+1))/(a+b)) := by
  have h1 : max 1 ((ratio n (a+1) b + b/(a+n)*ratio n a (b+1))/2) =
      max (ratio n (a+1) b) ((ratio n (a+1) b+b/(a+n)*ratio n a (b+1))/2) :=
    le_antisymm (max_le_max (ratio_ge_one _ _ _) le_rfl)
      (max_le (propagation n ha hb).1 (le_max_right _ _))
  unfold value
  rw [ratio,h1,mul_max_of_nonneg _ _ (heads_pos (n+1) ha hb).le]
  congr 1
  · rw [heads]; ring
  rw [heads,heads_swap n ha hb]
  field_simp

theorem value_ge_one (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) : 1 ≤ value n a b := by
  induction n generalizing a b with
  | zero => norm_num [value,heads,ratio]
  | succ n ih =>
    rw [dynamic n ha hb]
    apply le_max_of_le_right
    rw [le_div_iff₀ (by positivity : 0 < a+b)]
    linarith [mul_le_mul_of_nonneg_left (ih (show 0 < a+1 by positivity) hb) ha.le,
      mul_le_mul_of_nonneg_left (ih ha (show 0 < b+1 by positivity)) hb.le]

end
end BetaGame
