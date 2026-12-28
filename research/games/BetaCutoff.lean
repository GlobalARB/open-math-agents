import research.games.BetaBellman
import Mathlib.Topology.Order.IntermediateValue

namespace BetaGame
noncomputable section

/-- The normalized cost of losing on the first toss, for n+1 tosses. -/
def test (n : ℕ) (a b : ℝ) : ℝ := b/(a+n)*ratio n a (b+1)

theorem ratio_eq_iff_test (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ratio (n+1) a b = 1 ↔ test n a b ≤ 1 := by
  unfold test
  constructor
  · intro h
    rw [ratio] at h
    linarith [(le_max_right 1 ((ratio n (a+1) b+b/(a+n)*ratio n a (b+1))/2)),
      ratio_ge_one n (a+1) b]
  · intro h
    apply le_antisymm _ (ratio_ge_one _ _ _)
    by_contra! h'
    exact (not_le.mpr (h'.trans ((propagation n ha hb).2 h').2)) h

theorem test_strict (n : ℕ) {a b b' : ℝ} (ha : 0<a) (hb : 0≤b) (h : b<b') :
    test n a b < test n a b' := by
  have hh : ratio n a (b+1) ≤ ratio n a (b'+1) :=
    ratio_mono n ha (by linarith) le_rfl (by linarith) (by positivity)
  have hh' : 0<ratio n a (b+1) := lt_of_lt_of_le zero_lt_one (ratio_ge_one _ _ _)
  unfold test
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right h (show 0<a+n by positivity)) hh')
    (mul_le_mul_of_nonneg_left hh (div_nonneg (by linarith) (by positivity)))

theorem ratio_continuous (n : ℕ) (a : ℝ) : Continuous (ratio n a) := by
  induction n generalizing a with
  | zero =>
    simp only [show ratio 0 a = fun _ => 1 by funext b; rfl]
    exact continuous_const
  | succ n ih =>
    have h : ratio (n+1) a = fun b =>
        max 1 ((ratio n (a+1) b+b/(a+n)*ratio n a (b+1))/2) := by funext b; rfl
    rw [h]
    exact continuous_const.max (((ih _).add ((continuous_id.div_const _).mul
      ((ih a).comp (continuous_id.add continuous_const)))).div_const _)

private theorem exists_cutoff (n : ℕ) {a : ℝ} (ha : 0<a) :
    ∃ b, 0<b ∧ test n a b = 1 := by
  have hh : Continuous (test n a) :=
    (continuous_id.div_const _).mul ((ratio_continuous n a).comp
      (continuous_id.add continuous_const))
  have h0 : test n a 0 = 0 := by simp [test]
  have h1 : 1 ≤ test n a (a+n) := by
    rw [test,div_self (by positivity : a+n≠0),one_mul]
    exact ratio_ge_one _ _ _
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (show (0:ℝ)≤a+n by positivity)
    hh.continuousOn (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by linarith [h0],h1⟩)
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,he⟩
  intro hn
  subst b
  linarith

/-- Critical second shape parameter at fixed first parameter and horizon. -/
def cutoff : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, a => if ha : 0<a then (exists_cutoff n ha).choose else 0

theorem cutoff_spec (n : ℕ) {a : ℝ} (ha : 0<a) :
    0<cutoff (n+1) a ∧ test n a (cutoff (n+1) a) = 1 := by
  rw [cutoff,dif_pos ha]
  exact (exists_cutoff n ha).choose_spec

theorem ratio_eq_iff_cutoff (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    ratio n a b = 1 ↔ b ≤ cutoff n a := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n =>
    rw [ratio_eq_iff_test n ha hb]
    obtain ⟨h0,he⟩ := cutoff_spec n ha
    constructor
    · intro h
      exact le_of_not_gt (fun h' => by linarith [test_strict n ha h0.le h'])
    · intro h
      rcases h.eq_or_lt with h|h
      · rw [h,he]
      exact (test_strict n ha hb.le h).le.trans he.le

end
end BetaGame
