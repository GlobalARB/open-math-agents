import research.games.BetaBellman
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The initial decision with priors proportional to the horizon

The sign of a fixed entropy expression classifies the optimal initial
action at parameters a=A*N, b=B*N. This includes the critical curve.
-/
namespace BetaGame
noncomputable section
open Real Filter

variable {a b : ℝ}

/-- Revealing the bias to the player would give a payoff bounded by
one plus the payoff from always betting. This proof uses only the Bellman law. -/
private theorem never_bet (n : ℕ) (ha : 0<a) (hb : 0<b) (h : a+n ≤ b+1) :
    value n a b ≤ 1 := by
  induction n generalizing a b with
  | zero => simp [value,heads,ratio]
  | succ n ih =>
    push_cast at h
    have nh : 0≤(n:ℝ) := by positivity
    have h1 := ih (show 0<a+1 by positivity) hb (by linarith)
    have h0 := ih ha (show 0<b+1 by positivity) (by linarith)
    rw [dynamic n ha hb]
    apply max_le
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith

private theorem final_step (n : ℕ) (ha : 0<a) (_hb : 0<b) :
    heads (n+1) a b = 2*(a+n)/(a+b+n) * heads n a b := by
  induction n generalizing a with
  | zero => simp [heads]
  | succ n ih =>
    rw [heads,ih (show 0<a+1 by positivity),heads]
    push_cast
    rw [show a+1+n=a+(n+1) by ring,show a+1+b+n=a+b+(n+1) by ring]
    ring

private theorem wait_identity (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (a*heads n (a+1) b + b*heads n a (b+1))/(a+b) = heads n a b := by
  have he := final_step n ha hb
  rw [heads] at he
  rw [heads_swap n ha hb]
  calc
    _ = (2*a/(a+b)*heads n (a+1) b) / (2*(a+n)/(a+b+n)) := by field_simp; ring
    _ = _ := by rw [he]; field_simp

private theorem stop_or_wait (n : ℕ) (ha : 0<a) (hb : 0<b) :
    value (n+1) a b = max (heads (n+1) a b)
      ((a*value n (a+1) b+b*value n a (b+1))/(a+b)) := by
  have h1 := heads_pos (n+1) ha hb
  unfold value
  rw [ratio, mul_max_of_nonneg _ _ h1.le, mul_one,heads_swap n ha hb]
  congr 1
  rw [heads]
  field_simp


private theorem wait_aux (n : ℕ) (ha : 0<a) (hb : 0<b)
    (h1 : value n (a+1) b ≤ 1+heads n (a+1) b)
    (h2 : value n a (b+1) ≤ 1+heads n a (b+1)) :
    (a*value n (a+1) b + b*value n a (b+1))/(a+b) ≤ 1 + heads n a b := by
  rw [← wait_identity n ha hb]
  have e : ∀ x : ℝ, 1 + x/(a+b) = (a+b+x)/(a+b) := by
    intro x; field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem payoff_envelope (n : ℕ) (ha : 0<a) (hb : 0<b) :
    value n a b ≤ 1 + heads n a b := by
  induction n generalizing a b with
  | zero => norm_num [value,heads,ratio]
  | succ n ih =>
    rcases le_total b (a+n) with h|h
    · rw [stop_or_wait n ha hb]
      refine max_le (by linarith) ?_
      have hu : heads n a b ≤ heads (n+1) a b := by
        rw [final_step n ha hb]
        exact le_mul_of_one_le_left (heads_pos n ha hb).le
          ((one_le_div (by positivity)).mpr (by linarith))
      exact (wait_aux n ha hb (ih (by positivity) hb) (ih ha (by positivity))).trans
        (add_le_add le_rfl hu)
    · exact (never_bet (n+1) ha hb (by push_cast; linarith)).trans
        (le_add_of_nonneg_right (heads_pos (n+1) ha hb).le)

theorem bet_of_gap (n : ℕ) (ha : 0<a) (hb : 0<b)
    (gap : 1 + heads n a b < heads (n+1) a b) : ratio (n+1) a b = 1 := by
  have hw := wait_aux n ha hb (payoff_envelope _ (by positivity) hb)
    (payoff_envelope _ ha (by positivity))
  have he := stop_or_wait n ha hb
  rw [max_eq_left (hw.trans gap.le)] at he
  exact (mul_left_cancel₀ (heads_pos (n+1) ha hb).ne'
    (show heads (n+1) a b * ratio (n+1) a b = heads (n+1) a b * 1 by
      rw [mul_one]; exact he))


private def corr (x : ℝ) := (x+1) * log ((x+1)/x)

private lemma corr_bounds (ha : 0<a) :
    corr a ≤ 1 + (log (a+1) - log a) ∧ 1 ≤ corr a := by
  have hl := log_le_sub_one_of_pos (by positivity : 0<a/(a+1))
  have hu := log_le_sub_one_of_pos (by positivity : 0<(a+1)/a)
  unfold corr
  constructor
  · have h : a * log ((a+1)/a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hu ha.le).trans (le_of_eq (by field_simp; ring))
    rw [← log_div (by positivity) ha.ne']
    linarith
  · rw [log_div (by positivity) ha.ne']
    rw [log_div ha.ne' (by positivity)] at hl
    have h : (a+1)*(a/(a+1)-1) = -1 := by field_simp; ring
    linarith only [h,mul_le_mul_of_nonneg_left hl (by positivity : 0≤a+1)]

private lemma corr_lt (ha : 0<a) (hb : 0<b) : corr (a+b) < corr a := by
  have h1 := log_lt_sub_one_of_pos (by positivity : 0<(a+b+1)/(a+b))
    (ne_of_gt ((one_lt_div (by positivity)).mpr (by linarith)))
  have h2 := log_le_sub_one_of_pos (by positivity : 0<(a*(a+b+1))/((a+1)*(a+b)))
  have h3 : b*((a+b+1)/(a+b)-1) + (a+1)*(a*(a+b+1)/((a+1)*(a+b))-1) = 0 := by
    field_simp
    ring
  rw [log_div (by positivity) (by positivity)] at h1
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h2
  unfold corr
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h1 hb,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0≤a+1),h3]

private def area (a b t : ℝ) :=
  t*log 2 + (a+t)*log (a+t) - a*log a - (a+b+t)*log (a+b+t) + (a+b)*log (a+b)

private lemma step_area (n : ℕ) (ha : 0<a) (hb : 0<b) :
    area a b (n+1) - log (heads (n+1) a b) =
      area a b n - log (heads n a b) + corr (a+n) - corr (a+n+b) := by
  rw [final_step n ha hb,log_mul (by positivity) (heads_pos n ha hb).ne',
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  unfold area corr
  rw [show a+(n+1:ℝ)=a+n+1 by ring,show a+b+(n+1:ℝ)=a+b+n+1 by ring,
    show a+n+b=a+b+n by ring,log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  ring

private lemma log_bounds (n : ℕ) (ha : 0<a) (hb : 0<b) :
    0 ≤ area a b n - log (heads n a b) ∧
    area a b n - log (heads n a b) ≤ log (a+n) - log a := by
  induction n with
  | zero => simp [area,heads]
  | succ n ih =>
    rw [Nat.cast_succ,step_area n ha hb,show a+(n+1:ℝ)=a+n+1 by ring]
    have h1 : 0<a+n := by positivity
    constructor
    · linarith only [ih.1,corr_lt h1 hb]
    · linarith only [ih.2,(corr_bounds h1).1,(corr_bounds (add_pos h1 hb)).2]

/-- Logarithmic growth rate of the all-in payoff along a ray of priors. -/
def phase (A B : ℝ) := area A B 1

private lemma scale_area (ha : 0<a) (hb : 0<b) {t : ℝ} (ht : 0<t) :
    area (a*t) (b*t) t = t*phase a b := by
  unfold phase area
  rw [show a*t+t=(a+1)*t by ring,show a*t+b*t=(a+b)*t by ring,
    show (a+b)*t+t=(a+b+1)*t by ring]
  simp only [log_mul (by positivity : a+1≠0) ht.ne',
    log_mul ha.ne' ht.ne',log_mul (by positivity : a+b+1≠0) ht.ne',
    log_mul (by positivity : a+b≠0) ht.ne']
  ring

/-- Finite-size control including the sign of the discretization error. -/
theorem ray_error (ha : 0<a) (hb : 0<b) {n : ℕ} (hn : 0<n) :
    0 < (n:ℝ)*phase a b - log (heads n (a*n) (b*n)) ∧
    (n:ℝ)*phase a b - log (heads n (a*n) (b*n)) ≤ log ((a+1)/a) := by
  have hn' : 0<(n:ℝ) := by positivity
  have h1 : 0<a*n := by positivity
  have h2 : 0<b*n := by positivity
  rw [← scale_area ha hb hn']
  constructor
  · generalize a*(n:ℝ) = x at h1 ⊢
    generalize b*(n:ℝ) = y at h2 ⊢
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.cast_succ,step_area n h1 h2]
      linarith only [(log_bounds n h1 h2).1,corr_lt (show 0<x+n by positivity) h2]
  · apply (log_bounds n h1 h2).2.trans
    rw [show a*n+(n:ℝ)=(a+1)*n by ring,log_mul (by positivity) hn'.ne',
      log_mul ha.ne' hn'.ne',log_div (by positivity) ha.ne']
    linarith

theorem wait_on_ray (ha : 0<a) (hb : 0<b) (hs : phase a b ≤ 0)
    {n : ℕ} (hn : 0<n) : 1 < ratio n (a*n) (b*n) := by
  have h1 : 0<a*n := by positivity
  have h2 : 0<b*n := by positivity
  have h0 := heads_pos n h1 h2
  have hsmall : heads n (a*n) (b*n) < 1 := by
    apply (log_lt_log_iff h0 zero_lt_one).mp
    rw [log_one]
    linarith [(ray_error ha hb hn).1, mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α:=ℝ) n) hs]
  have hv := value_ge_one n h1 h2
  unfold value at hv
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h h0.le]

#print axioms ray_error
#print axioms wait_on_ray

/-- The last factor dominates the geometric mean, since the factors increase. -/
private theorem log_final (ha : 0<a) (hb : 0<b) (n : ℕ) :
    log (heads (n+1) a b) ≤ (n+1:ℝ) * log (2*(a+n)/(a+b+n)) := by
  induction n with
  | zero => simp [heads]
  | succ n ih =>
    rw [final_step (n+1) ha hb,log_mul (by positivity) (heads_pos _ ha hb).ne',Nat.cast_succ]
    have hu : log (2*(a+n)/(a+b+n)) ≤ log (2*(a+(n+1:ℝ))/(a+b+(n+1:ℝ))) := by
      apply log_le_log (by positivity)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    linarith only [ih,mul_le_mul_of_nonneg_left hu (by positivity : 0≤(n:ℝ)+1)]

/-- On the positive side the all-in payoff eventually beats even the
upper bound for a strategy that skips the first round. -/
theorem bet_on_ray (ha : 0<a) (hb : 0<b) (hs : 0<phase a b) :
    ∀ᶠ n : ℕ in atTop, ratio n (a*n) (b*n) = 1 := by
  let c := exp (-(phase a b/2))
  have hc : c < 1 := exp_lt_one_iff.mpr (by linarith)
  have hpos : 0<1-c := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt
    ((log ((a+1)/a) + |log (1/(1-c))|)/(phase a b/2))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hbig := (div_lt_iff₀ (by positivity : 0<phase a b/2)).mp
    (lt_of_lt_of_le hN (show (N:ℝ)≤n by exact_mod_cast hn))
  have h1 : 0<a*n := by positivity
  have h2 : 0<b*n := by positivity
  have he := (ray_error ha hb hn').2
  have hlog : (n:ℝ)*(phase a b/2) < log (heads n (a*n) (b*n)) := by
    linarith [abs_nonneg (log (1/(1-c)))]
  have hlarge : 1/(1-c) < heads n (a*n) (b*n) := by
    apply (log_lt_log_iff (by positivity) (heads_pos n h1 h2)).mp
    linarith [le_abs_self (log (1/(1-c))),mul_pos (show 0 < (n:ℝ) by positivity) hs]
  generalize a*(n:ℝ) = x at h1 hlarge hlog ⊢
  generalize b*(n:ℝ) = y at h2 hlarge hlog ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  rw [Nat.cast_succ] at hlog
  have hl : phase a b/2 < log (2*(x+k)/(x+y+k)) :=
    (mul_lt_mul_iff_right₀ (by positivity : 0<(k:ℝ)+1)).mp
      (hlog.trans_le (log_final h1 h2 k))
  have hratio : heads k x y ≤ c * heads (k+1) x y := by
    rw [final_step k h1 h2,← mul_assoc]
    apply le_mul_of_one_le_left (heads_pos k h1 h2).le
    unfold c
    rw [exp_neg,inv_mul_eq_div,one_le_div (by positivity)]
    exact ((lt_log_iff_exp_lt (by positivity)).mp hl).le
  apply bet_of_gap k h1 h2
  have hL := (div_lt_iff₀ hpos).mp hlarge
  linarith

#print axioms bet_on_ray
end
end BetaGame
