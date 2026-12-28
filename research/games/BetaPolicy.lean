import research.games.BetaCutoff
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Posterior betting strategies for a beta-biased coin

The stake at each history can be any fraction of current wealth from zero to one.
The initial bias is sampled *once*. Conditional on that single bias the
two subtrees use the same bias. The posterior recursion follows by integration.
-/
namespace BetaGame
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- A policy supplies a stake at every nonterminal history, even off the
path followed in a particular realization. -/
inductive Strategy : ℕ → Type where
  | stop : Strategy 0
  | play {n : ℕ} (x : Set.Icc (0:ℝ) 1) (win lose : Strategy n) : Strategy (n+1)

variable {n : ℕ} {a b : ℝ}

def reward {n : ℕ} (s : Strategy n) (p : ℝ) : ℝ≥0∞ :=
  match s with
  | .stop => 1
  | .play x w l =>
    ENNReal.ofReal p * (ENNReal.ofReal (1+(x:ℝ)) * reward w p) +
    ENNReal.ofReal (1-p) * (ENNReal.ofReal (1-(x:ℝ)) * reward l p)

/-- Payoff under the beta prior, with unit wealth at the start. -/
def expected (a b : ℝ) (s : Strategy n) : ℝ≥0∞ :=
  ∫⁻ p, reward s p ∂betaMeasure a b

private lemma meas_reward (s : Strategy n) : Measurable (reward s) := by
  induction s with
  | stop => exact measurable_const
  | play x w l hw hl =>
    simp only [show reward (.play x w l) = fun p =>
        ENNReal.ofReal p * (ENNReal.ofReal (1+(x:ℝ)) * reward w p) +
        ENNReal.ofReal (1-p) * (ENNReal.ofReal (1-(x:ℝ)) * reward l p) by rfl]
    fun_prop

private theorem beta_shift (ha : 0<a) (hb : 0<b) :
    beta (a+1) b = (a/(a+b))*beta a b := by
  have hg := Real.Gamma_pos_of_pos (add_pos ha hb)
  unfold beta
  rw [show a+1+b=a+b+1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp

private theorem head_density (ha : 0<a) (hb : 0<b) (p : ℝ) :
    betaPDF a b p * ENNReal.ofReal p =
      ENNReal.ofReal (a/(a+b))*betaPDF (a+1) b p := by
  by_cases h : 0 < p ∧ p < 1
  · have he := Real.rpow_add_one h.1.ne' (a-1)
    rw [sub_add_cancel] at he
    rw [betaPDF_of_pos_lt_one h.1 h.2, betaPDF_of_pos_lt_one h.1 h.2,
      ← ENNReal.ofReal_mul' h.1.le, ← ENNReal.ofReal_mul (by positivity),
      beta_shift ha hb, add_sub_cancel_right, he]
    have ht := beta_pos ha hb
    congr 1
    field_simp
  · simp [betaPDF_eq, h]

private theorem tail_density (ha : 0<a) (hb : 0<b) (p : ℝ) :
    betaPDF a b p * ENNReal.ofReal (1-p) =
      ENNReal.ofReal (b/(a+b))*betaPDF a (b+1) p := by
  by_cases h : 0 < p ∧ p < 1
  · have h1 := sub_pos.mpr h.2
    have hs : beta a (b+1) = (b/(a+b))*beta a b := by
      have he (x y : ℝ) : beta x y = beta y x := by
        unfold beta
        rw [mul_comm,add_comm]
      rw [he, beta_shift hb ha, he b a, add_comm b a]
    have he := Real.rpow_add_one h1.ne' (b-1)
    rw [sub_add_cancel] at he
    rw [betaPDF_of_pos_lt_one h.1 h.2, betaPDF_of_pos_lt_one h.1 h.2,
      ← ENNReal.ofReal_mul' h1.le, ← ENNReal.ofReal_mul (by positivity),
      hs, add_sub_cancel_right, he]
    have ht := beta_pos ha hb
    congr 1
    field_simp
  · simp [betaPDF_eq,h]

private lemma prior_formula (s : Strategy n) (a b : ℝ) :
    expected a b s = ∫⁻ p, betaPDF a b p * reward s p := by
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_betaPDFReal a b).ennreal_ofReal (meas_reward s)

theorem expected_play (ha : 0<a) (hb : 0<b)
    (x : Set.Icc (0:ℝ) 1) (w l : Strategy n) :
    expected a b (.play x w l) =
      ENNReal.ofReal (a/(a+b)*(1+(x:ℝ))) * expected (a+1) b w +
      ENNReal.ofReal (b/(a+b)*(1-(x:ℝ))) * expected a (b+1) l := by
  rw [prior_formula,prior_formula,prior_formula]
  have hw : Measurable (fun p => betaPDF (a+1) b p * reward w p) := (measurable_betaPDFReal (a+1) b).ennreal_ofReal.mul (meas_reward w)
  have hl : Measurable (fun p => betaPDF a (b+1) p * reward l p) := (measurable_betaPDFReal a (b+1)).ennreal_ofReal.mul (meas_reward l)
  rw [← lintegral_const_mul _ hw, ← lintegral_const_mul _ hl,
    ← lintegral_add_left (measurable_const.fun_mul hw)]
  apply lintegral_congr
  intro p
  rw [reward,mul_add,← mul_assoc,← mul_assoc (betaPDF a b p),head_density ha hb,
    tail_density ha hb, ENNReal.ofReal_mul (by positivity : 0 ≤ a/(a+b)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ b/(a+b))]
  congr 1 <;> ac_rfl

#print axioms expected_play

/-- At a tie choose to bet. Once betting starts, the surviving branch
will continue to bet by the propagation inequality for the ratios. -/
def best : (n : ℕ) → ℝ → ℝ → Strategy n
  | 0, _, _ => .stop
  | n+1,a,b => .play (if ratio (n+1) a b = 1 then 1 else 0)
      (best n (a+1) b) (best n a (b+1))

private def playValue (n : ℕ) (a b x : ℝ) :=
  a/(a+b)*(1+x)*value n (a+1) b + b/(a+b)*(1-x)*value n a (b+1)

private theorem play_exact (n : ℕ) (ha : 0<a) (hb : 0<b) (x : Set.Icc (0:ℝ) 1) :
    ENNReal.ofReal (a/(a+b)*(1+(x:ℝ))) * ENNReal.ofReal (value n (a+1) b) +
    ENNReal.ofReal (b/(a+b)*(1-(x:ℝ))) * ENNReal.ofReal (value n a (b+1)) =
    ENNReal.ofReal (playValue n a b x) := by
  have hh := value_ge_one n (show 0<a+1 by positivity) hb
  have ht := value_ge_one n ha (show 0<b+1 by positivity)
  have hu : 0 ≤ a/(a+b)*(1+(x:ℝ)) :=
    mul_nonneg (by positivity) (add_nonneg zero_le_one x.property.1)
  have hv : 0 ≤ b/(a+b)*(1-(x:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr x.property.2)
  rw [← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hv,
      ← ENNReal.ofReal_add (mul_nonneg hu (by linarith)) (mul_nonneg hv (by linarith))]
  rfl

private theorem play_zero (n : ℕ) (a b : ℝ) :
    playValue n a b 0 = (a*value n (a+1) b+b*value n a (b+1))/(a+b) := by
  unfold playValue
  ring

private theorem play_one (n : ℕ) (a b : ℝ) :
    playValue n a b 1 = 2*a/(a+b)*value n (a+1) b := by
  unfold playValue
  ring

private theorem play_bound (n : ℕ) (ha : 0<a) (hb : 0<b) (x : Set.Icc (0:ℝ) 1) :
    playValue n a b x ≤ value (n+1) a b := by
  have hd := dynamic n ha hb
  rw [← play_one, ← play_zero] at hd
  have h1 : playValue n a b 1 ≤ value (n+1) a b := hd.symm ▸ le_max_left _ _
  have h0 : playValue n a b 0 ≤ value (n+1) a b := hd.symm ▸ le_max_right _ _
  have e : playValue n a b x = x.val * playValue n a b 1 +
      (1-x.val) * playValue n a b 0 := by unfold playValue; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h1 x.property.1,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr x.property.2)]

private theorem play_best (n : ℕ) (ha : 0<a) (hb : 0<b) :
    playValue n a b (if ratio (n+1) a b = 1 then 1 else 0) = value (n+1) a b := by
  split_ifs with h
  · have h' := (propagation n ha hb).1
    have hx := (h'.trans_eq h).antisymm (ratio_ge_one _ _ _)
    rw [play_one,value,value,h,hx,heads]
    ring
  · have lt : 1 < ratio (n+1) a b := lt_of_le_of_ne (ratio_ge_one ..) (Ne.symm h)
    have hl := (propagation n ha hb).2 lt
    have bet : 2*a/(a+b)*value n (a+1) b < value (n+1) a b := by
      unfold value
      rw [← mul_assoc,heads]
      have hp := heads_pos (n+1) ha hb
      rw [heads] at hp
      exact mul_lt_mul_of_pos_left hl.1 hp
    rw [play_zero]
    have hd := dynamic n ha hb
    rw [hd] at bet
    exact (max_eq_right (lt_of_not_ge (fun he => bet.ne (max_eq_left he).symm)).le).symm.trans hd.symm

theorem best_attains (n : ℕ) (ha : 0<a) (hb : 0<b) :
    expected a b (best n a b) = ENNReal.ofReal (value n a b) := by
  induction n generalizing a b with
  | zero =>
    have := isProbabilityMeasureBeta ha hb
    simp [best,expected,reward,value,heads,ratio]
  | succ n ih =>
    rw [best,expected_play ha hb, ih (show 0<a+1 by positivity) hb,
        ih ha (show 0<b+1 by positivity), play_exact n ha hb]
    rw [← play_best n ha hb]
    split <;> rfl

theorem optimal_value (n : ℕ) (ha : 0<a) (hb : 0<b) :
    IsGreatest (Set.range (fun s : Strategy n => expected a b s)) (ENNReal.ofReal (value n a b)) := by
  refine ⟨⟨best n a b,best_attains n ha hb⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  change expected a b s ≤ _
  induction s generalizing a b with
  | stop =>
    exact (best_attains 0 ha hb).le
  | @play n x w l hw hl =>
    rw [expected_play ha hb]
    apply le_trans (add_le_add
      (mul_le_mul_right (hw (show 0<a+1 by positivity) hb) _)
      (mul_le_mul_right (hl ha (show 0<b+1 by positivity)) _))
    rw [play_exact n ha hb]
    exact ENNReal.ofReal_le_ofReal (play_bound _ ha hb x)

#print axioms best_attains
#print axioms optimal_value

/-- A prescribed first stake can occur in an optimal policy. -/
def optimalStake (n : ℕ) (a b : ℝ) (x : Set.Icc (0:ℝ) 1) :=
  ∃ w l : Strategy n, expected a b (.play x w l) = ENNReal.ofReal (value (n+1) a b)

private theorem optimalStake_iff_play (n : ℕ) (ha : 0<a) (hb : 0<b) (x : Set.Icc (0:ℝ) 1) :
    optimalStake n a b x ↔ playValue n a b x = value (n+1) a b := by
  constructor
  · rintro ⟨w,l,h⟩
    have hw := (optimal_value n (show 0<a+1 by positivity) hb).2 ⟨w,rfl⟩
    have hl := (optimal_value n ha (show 0<b+1 by positivity)).2 ⟨l,rfl⟩
    have hu : expected a b (.play x w l) ≤ ENNReal.ofReal (playValue n a b x) := by
      rw [expected_play ha hb, ← play_exact n ha hb x]
      exact add_le_add (mul_le_mul_right hw _) (mul_le_mul_right hl _)
    rw [h] at hu
    apply le_antisymm (play_bound n ha hb x)
    by_contra! hlt
    have hv : 0 < value (n+1) a b := lt_of_lt_of_le zero_lt_one (value_ge_one _ ha hb)
    exact hu.not_gt ((ENNReal.ofReal_lt_ofReal_iff hv).mpr hlt)
  · intro h
    refine ⟨best n (a+1) b,best n a (b+1),?_⟩
    rw [expected_play ha hb,best_attains _ (by positivity) hb,
        best_attains _ ha (by positivity),play_exact n ha hb,h]

private theorem play_formula (n : ℕ) (ha : 0<a) (hb : 0<b) (x : ℝ) :
    playValue n a b x = heads (n+1) a b *
      (((1+x)*ratio n (a+1) b+(1-x)*test n a b)/2) := by
  unfold playValue value test
  rw [heads_swap n ha hb,heads]
  field_simp

/-- The exact set of optimal first stakes. All fractions work at the
unique threshold, while away from the threshold the decision is forced. -/
theorem initial_decision (n : ℕ) (ha : 0<a) (hb : 0<b) (x : Set.Icc (0:ℝ) 1) :
    optimalStake n a b x ↔
      (b < cutoff (n+1) a → x.val = 1) ∧ (cutoff (n+1) a < b → x.val = 0) := by
  rw [optimalStake_iff_play n ha hb,play_formula n ha hb,value,
    mul_right_inj' (heads_pos (n+1) ha hb).ne']
  obtain ⟨hc,he⟩ := cutoff_spec n ha
  rcases le_or_gt b (cutoff (n+1) a) with h|h
  · have h1 := (ratio_eq_iff_cutoff _ ha hb (by omega : 0<n+1)).mpr h
    have hh := ((propagation n ha hb).1.trans_eq h1).antisymm (ratio_ge_one _ _ _)
    rw [hh,h1]
    rcases h.eq_or_lt with h|h
    · rw [h,he]
      simp
    · have ht : test n a b < 1 := (test_strict n ha hb.le h).trans_eq he
      simp only [h, h.not_gt, true_implies, false_implies, and_true]
      constructor
      · intro heq
        by_contra hx
        have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne x.property.2 hx)) (sub_pos.mpr ht)
        linarith
      · intro heq
        rw [heq]; ring
  · have hn : ratio (n+1) a b ≠ 1 :=
      fun heq => h.not_ge ((ratio_eq_iff_cutoff _ ha hb (by omega : 0<n+1)).mp heq)
    have ht := (propagation n ha hb).2 (lt_of_le_of_ne (ratio_ge_one _ _ _) (Ne.symm hn))
    have ht' : ratio n (a+1) b < test n a b := ht.1.trans ht.2
    have hbest := play_best n ha hb
    rw [if_neg hn,play_formula n ha hb,value,
      mul_right_inj' (heads_pos (n+1) ha hb).ne'] at hbest
    simp only [h,h.not_gt,true_implies,false_implies,true_and]
    constructor
    · intro heq
      by_contra hx
      have hp := mul_pos (lt_of_le_of_ne x.property.1 (Ne.symm hx)) (sub_pos.mpr ht')
      linarith
    · intro heq
      rw [heq]
      exact hbest

#print axioms initial_decision
end
end BetaGame
