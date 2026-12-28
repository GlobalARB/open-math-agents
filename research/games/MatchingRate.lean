import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

noncomputable section
open Filter Topology Set Real

namespace MatchingRate

/-- Loss factor from balancing two unanimity probabilities using m pairs. -/
def cost (m : ℕ) (t : ℝ) : ℝ := exp (-(m:ℝ) * log (cosh (t/m)))

private lemma dslope_tendsto {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (dslope f x) (𝓝 x) (𝓝 d) := by
  have h := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto
  rwa [dslope_same, hf.deriv] at h

private lemma cost_identity (m : ℕ) (t : ℝ) :
    cost m t = (cosh (t / m) ^ m)⁻¹ := by
  rw [cost, neg_mul, exp_neg, exp_nat_mul, exp_log (cosh_pos _)]

private lemma cost_mem (m : ℕ) (t : ℝ) : cost m t ∈ Ioc (0:ℝ) 1 := by
  refine ⟨exp_pos _, ?_⟩
  rw [cost, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (log_nonneg (one_le_cosh _))

private lemma cosh_asymptotic {t : ℕ → ℝ} {l : ℝ} (ht : Tendsto t atTop (𝓝 l)) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (cosh (t m/m) - 1)) atTop (𝓝 (l^2 / 2)) := by
  have hx := (ht.div_atTop tendsto_natCast_atTop_atTop).div_const 2
  rw [zero_div] at hx
  have hs := (dslope_tendsto (hasDerivAt_sinh 0)).comp hx
  rw [cosh_zero] at hs
  have h := ((ht.mul hs).pow 2).div_const 2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m:ℝ) ≠ 0 := by positivity
  let u := t m / (m:ℝ) / 2
  have e : t m / (m:ℝ) = 2 * u := by unfold u; ring
  have hs' := sub_smul_dslope sinh 0 u
  rw [sub_zero, smul_eq_mul, sinh_zero, sub_zero] at hs'
  change (t m * dslope sinh 0 u)^2 / 2 = (m:ℝ)^2 * (cosh (t m / m) - 1)
  rw [e, cosh_two_mul, cosh_sq, ← hs']
  unfold u
  field_simp
  ring

private lemma log_asymptotic {t : ℕ → ℝ} {l : ℝ} (ht : Tendsto t atTop (𝓝 l)) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * log (cosh (t m/m))) atTop (𝓝 (l^2 / 2)) := by
  have hcosh : Tendsto (fun m : ℕ => cosh (t m/m)) atTop (𝓝 (cosh 0)) :=
    (hasDerivAt_cosh 0).continuousAt.tendsto.comp (ht.div_atTop tendsto_natCast_atTop_atTop)
  rw [cosh_zero] at hcosh
  have hl := (dslope_tendsto (hasDerivAt_log one_ne_zero)).comp hcosh
  rw [inv_one] at hl
  have h := (cosh_asymptotic ht).mul hl
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, mul_assoc]
  have h' := sub_smul_dslope log 1 (cosh (t m/m))
  rw [smul_eq_mul, log_one, sub_zero] at h'
  rw [h']

/-- The first-order correction holds even when the initial block varies with m. -/
theorem cost_asymptotic {t : ℕ → ℝ} {l : ℝ} (ht : Tendsto t atTop (𝓝 l)) :
    Tendsto (fun m : ℕ => (m:ℝ) * (1 - cost m (t m))) atTop (𝓝 (l^2 / 2)) ∧
    Tendsto (fun m : ℕ => cost m (t m)) atTop (𝓝 1) := by
  have ha := log_asymptotic ht
  have hb : Tendsto (fun m : ℕ => -(m:ℝ) * log (cosh (t m / m))) atTop (𝓝 0) := by
    have h := (ha.div_atTop tendsto_natCast_atTop_atTop).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hn : (m:ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨?_, by simpa [cost] using hb.rexp⟩
  have hc := (dslope_tendsto (hasDerivAt_exp 0)).comp hb
  rw [exp_zero] at hc
  have h := ha.mul hc
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  have he := sub_smul_dslope exp 0 (-(m:ℝ) * log (cosh (t m / m)))
  rw [smul_eq_mul, sub_zero, exp_zero] at he
  simp only [Function.comp_apply, cost]
  rw [show 1 - exp (-(m:ℝ) * log (cosh (t m / m))) =
    - (exp (-(m:ℝ) * log (cosh (t m / m))) - 1) by ring, ← he]
  ring

def skew (A B : ℝ) : ℝ := (log B - log A)/2

def pairBias (m : ℕ) (t : ℝ) : ℝ := exp (t/m) / (2*cosh (t/m))

def balanced (A B : ℝ) (m : ℕ) := sqrt (A*B) * cost m (skew A B)

private lemma pairBias_eq (m : ℕ) (t : ℝ) :
    2 * pairBias m t = exp (t/m) / cosh (t/m) ∧
    2 * (1 - pairBias m t) = exp (-(t/m)) / cosh (t/m) := by
  have hc := (cosh_pos (t/m)).ne'
  unfold pairBias
  constructor
  · field_simp
  · field_simp
    linarith [cosh_eq (t/m)]

lemma pairBias_mem (m : ℕ) (t : ℝ) : pairBias m t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := pairBias_eq m t
  constructor
  · linarith [div_pos (exp_pos (t/m)) (cosh_pos (t/m))]
  · linarith [div_pos (exp_pos (-(t/m))) (cosh_pos (t/m))]

private lemma skew_eq {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    A * exp (skew A B) = sqrt (A*B) ∧ B * exp (-skew A B) = sqrt (A*B) := by
  have h : A * exp (skew A B) = B * exp (-skew A B) := by
    calc
      _ = exp (log A + skew A B) := by rw [exp_add, exp_log ha]
      _ = exp (log B + -skew A B) := by unfold skew; congr 1; ring
      _ = _ := by rw [exp_add, exp_log hb]
  have h' : A * exp (skew A B) = sqrt (A*B) := by
    symm
    apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    nth_rw 2 [h]
    rw [exp_neg]
    have he := (exp_pos (skew A B)).ne'
    field_simp
  exact ⟨h', h.symm.trans h'⟩

private lemma weighted {m : ℕ} (hm : 0 < m) (A t : ℝ) :
    A * (exp (t/m) / cosh (t/m)) ^ m = A * exp t * cost m t := by
  have hn : (m:ℝ) ≠ 0 := by positivity
  rw [div_pow, ← exp_nat_mul, mul_div_cancel₀ _ hn, cost_identity, div_eq_mul_inv, mul_assoc]

private lemma balances {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {m : ℕ} (hm : 0 < m) :
    A * (2 * pairBias m (skew A B)) ^ m = balanced A B m ∧
    B * (2 * (1-pairBias m (skew A B))) ^ m = balanced A B m := by
  obtain ⟨h₁, h₂⟩ := skew_eq ha hb
  obtain ⟨p₁, p₂⟩ := pairBias_eq m (skew A B)
  rw [p₁, p₂, weighted hm, h₁, ← neg_div, ← cosh_neg (skew A B / m), ← neg_div, weighted hm,
      h₂, balanced, cost_identity, cost_identity, neg_div, cosh_neg]
  exact ⟨rfl, rfl⟩

def payoff (A B : ℝ) (m : ℕ) (p : ℝ) := min (A * (2*p)^m) (B * (2*(1-p))^m)

private lemma optimal_pair {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {m : ℕ} (hm : 0 < m) :
    payoff A B m (pairBias m (skew A B)) = balanced A B m ∧
    ∀ p ∈ Icc (0:ℝ) 1, payoff A B m p ≤ balanced A B m := by
  obtain ⟨h₁,h₂⟩ := balances ha hb hm
  refine ⟨by rw [payoff, h₁, h₂, min_self], ?_⟩
  rintro p ⟨hp,hp'⟩
  rcases le_total p (pairBias m (skew A B)) with h|h
  · apply min_le_of_left_le
    rw [← h₁]
    gcongr
  · apply min_le_of_right_le
    rw [← h₂]
    gcongr

/-- The heads and tails probabilities of the threshold strategy on the triangle. -/
def heads (a : ℝ) := (1-a)^3
def tails (a : ℝ) := 3*a^2 - 2*a^3
def geom (a : ℝ) := sqrt (heads a * tails a)
def tilt (a : ℝ) := skew (heads a) (tails a)
def peak : ℝ := (7 - sqrt 17)/8

private lemma peak_facts : 7/20 < peak ∧ peak < 9/25 ∧ 4*peak^2 - 7*peak + 2 = 0 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hn := sqrt_nonneg (17:ℝ)
  unfold peak
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

private lemma peak_mem : peak ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [peak_facts.1], by linarith [peak_facts.2.1]⟩

private lemma pos {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : 0 < heads a ∧ 0 < tails a := by
  have h1 := sub_pos.mpr ha.2
  have h2 : 0 < 3 - 2*a := by linarith [ha.2]
  have h3 := ha.1
  unfold heads tails
  rw [show 3*a^2 - 2*a^3 = (3 - 2*a)*a^2 by ring]
  constructor <;> positivity

private lemma deriv_product (x : ℝ) : deriv (fun a => heads a * tails a) x =
    3*x*(1-x)^2*(4*x^2 - 7*x + 2) := by
  have h := hasDerivAt_id' x
  have hd := (((h.const_sub 1).pow 3).mul
    (((h.pow 2).const_mul 3).sub ((h.pow 3).const_mul 2))).deriv
  unfold heads tails
  refine hd.trans ?_
  norm_num [Pi.sub_apply, Pi.pow_apply]
  ring

private lemma product_lt {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hne : x ≠ peak) :
    heads x * tails x < heads peak * tails peak := by
  have hc : Continuous (fun a => heads a * tails a) := by unfold heads tails; fun_prop
  have he := peak_facts.2.2
  have hr := peak_facts.2.1
  rcases lt_or_gt_of_ne hne with h|h
  · have hmo : StrictMonoOn (fun a => heads a * tails a) (Icc 0 peak) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc.continuousOn
      rw [interior_Icc]
      rintro a ⟨ha,ha'⟩
      rw [deriv_product]
      have h1 : 0 < 1-a := by linarith
      have h2 : 0 < 4*a^2 - 7*a + 2 := by
        nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < 7-4*(peak+a) by linarith)]
      positivity
    exact hmo ⟨hx.1,h.le⟩ ⟨peak_mem.1.le,le_rfl⟩ h
  · have hmo : StrictAntiOn (fun a => heads a * tails a) (Icc peak 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc.continuousOn
      rw [interior_Icc]
      rintro a ⟨ha,ha'⟩
      rw [deriv_product]
      have h1 : 0 < 1-a := sub_pos.mpr ha'
      have h0 : 0 < a := peak_mem.1.trans ha
      apply mul_neg_of_pos_of_neg (by positivity)
      nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 7-4*(peak+a) by linarith)]
    exact hmo ⟨le_rfl,peak_mem.2.le⟩ ⟨h.le,hx.2⟩ h

private lemma geom_lt {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hne : x ≠ peak) :
    geom x < geom peak := by
  obtain ⟨h1,h2⟩ := pos peak_mem
  exact (sqrt_lt_sqrt_iff_of_pos (mul_pos h1 h2)).mpr (product_lt hx hne)

private lemma geom_max {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : geom x ≤ geom peak := by
  rcases eq_or_ne x peak with e|e
  · exact e ▸ le_rfl
  exact (geom_lt hx e).le

theorem positive_tilt : 0 < tilt peak := by
  have hA := (pos peak_mem).1
  have hp := peak_facts.1
  have hq := peak_facts.2.1
  have hd : heads peak < tails peak := by
    have h1 : (1-peak)^3 ≤ (1-7/20:ℝ)^3 := by
      have h : 0 ≤ 1-peak := by linarith
      gcongr
    have h2 : (7/20:ℝ)^2 * (3-2*(9/25)) ≤ peak^2 * (3-2*peak) := by
      have h : 0 ≤ peak := by linarith
      have h' : 0 ≤ 3-2*peak := by linarith
      gcongr
    unfold heads tails
    linarith
  exact half_pos (sub_pos.mpr (Real.strictMonoOn_log hA (hA.trans hd) hd))

/-- Exactly the proposed values on the right-hand side for n = 3 + 2m. -/
def groupPairsValues (m : ℕ) : Set ℝ :=
  {w | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
    w = min ((1 - a) ^ 3 * p ^ m) ((3 * a ^ 2 - 2 * a ^ 3) * (1 - p) ^ m)}

def G (m : ℕ) : ℝ := sSup (groupPairsValues m)

theorem attained (m : ℕ) : IsGreatest (groupPairsValues m) (G m) := by
  let D := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  let f : ℝ × ℝ → ℝ := fun x => min (heads x.1 * x.2^m) (tails x.1 * (1-x.2)^m)
  have hd : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous f := by unfold f heads tails; fun_prop
  have hn : D.Nonempty := ⟨(0,0), ⟨le_rfl,zero_le_one⟩, ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,hg⟩ := hd.exists_isMaxOn hn hc.continuousOn
  have h : IsGreatest (groupPairsValues m) (f (a,p)) := by
    refine ⟨⟨a,ha,p,hp,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hg (show (x,y) ∈ D from ⟨hx,hy⟩)
  rw [G, h.csSup_eq]
  exact h

private lemma rescale (a p : ℝ) (m : ℕ) :
    2^m * min (heads a * p^m) (tails a * (1-p)^m) = payoff (heads a) (tails a) m p := by
  rw [mul_min_of_nonneg _ _ (by positivity), payoff, mul_pow, mul_pow]
  congr 1 <;> ring

private lemma profile_upper {m : ℕ} (hm : 0 < m) {a p : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    payoff (heads a) (tails a) m p ≤ geom a * cost m (tilt a) := by
  rcases ha.1.eq_or_lt with e|e
  · subst a
    refine min_le_of_right_le ?_
    simp [tails, geom]
  rcases ha.2.eq_or_lt with e'|e'
  · subst a
    refine min_le_of_left_le ?_
    simp [heads, geom]
  obtain ⟨h1,h2⟩ := pos (show a ∈ Ioo (0:ℝ) 1 from ⟨e,e'⟩)
  exact (optimal_pair h1 h2 hm).2 p hp

private lemma profile_lower {m : ℕ} (hm : 0 < m) :
    geom peak * cost m (tilt peak) ≤ 2^m * G m := by
  obtain ⟨h1,h2⟩ := pos peak_mem
  let p := pairBias m (tilt peak)
  have h : min (heads peak * p^m) (tails peak * (1-p)^m) ≤ G m :=
    (attained m).2 ⟨peak,Ioo_subset_Icc_self peak_mem,p,pairBias_mem _ _,rfl⟩
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^m by positivity)
  rw [rescale] at h'
  exact (optimal_pair h1 h2 hm).1.ge.trans h'

private lemma geom_concentration {a : ℕ → ℝ} (ha : ∀ m, a m ∈ Icc (0:ℝ) 1)
    (ht : Tendsto (fun m => geom (a m)) atTop (𝓝 (geom peak))) :
    Tendsto a atTop (𝓝 peak) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let D := Icc (0:ℝ) 1 ∩ {x | ε ≤ dist x peak}
  have hd : IsCompact D := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hn : D.Nonempty
  · have hc : Continuous geom := by unfold geom heads tails; fun_prop
    obtain ⟨y,hy,hm⟩ := hd.exists_isMaxOn hn hc.continuousOn
    have hne : y ≠ peak := by
      intro e
      have h : ε ≤ dist y peak := hy.2
      rw [e, dist_self] at h
      exact (not_le.mpr hε) h
    filter_upwards [ht.eventually (lt_mem_nhds (geom_lt hy.1 hne))] with m h
    exact lt_of_not_ge fun h' => (not_le.mpr h) (hm (show a m ∈ D from ⟨ha m,h'⟩))
  exact Eventually.of_forall fun m => lt_of_not_ge fun h' => hn ⟨a m,ha m,h'⟩

/-- Every sequence of optimal triangle biases converges to the same interior
point. The proof avoids differentiating a maximizer chosen as a function of m. -/
theorem optimal_bias_limit {a : ℕ → ℝ} (ha : ∀ m, a m ∈ Icc (0:ℝ) 1)
    (hopt : ∀ m : ℕ, 0 < m → 2^m * G m ≤ geom (a m) * cost m (tilt (a m))) :
    Tendsto a atTop (𝓝 peak) := by
  apply geom_concentration ha
  have hl := (cost_asymptotic (tendsto_const_nhds (x := tilt peak))).2.const_mul (geom peak)
  rw [mul_one] at hl
  apply hl.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (profile_lower hm).trans ((hopt m hm).trans
      (mul_le_of_le_one_right (sqrt_nonneg _) (cost_mem _ _).2))
  exact Eventually.of_forall fun m => geom_max (ha m)

def coefficient := geom peak * (tilt peak ^ 2 / 2)

theorem coefficient_pos : 0 < coefficient := by
  obtain ⟨h1,h2⟩ := pos peak_mem
  have hp := positive_tilt
  unfold coefficient geom
  positivity

/-- Sharp first-order asymptotic of the optimized triangle-plus-pairs strategy.
The formal statement concerns precisely the proposed RHS, not the unrestricted game. -/
theorem first_order :
    Tendsto (fun m : ℕ => (m:ℝ) * (geom peak - 2^m * G m)) atTop (𝓝 coefficient) := by
  have hatt : ∀ m, ∃ a ∈ Icc (0:ℝ) 1, ∃ p ∈ Icc (0:ℝ) 1,
      G m = min (heads a * p^m) (tails a * (1-p)^m) :=
    fun m => (attained m).1
  choose a ha p hp he using hatt
  have hu : ∀ m : ℕ, 0 < m → 2^m * G m ≤ geom (a m) * cost m (tilt (a m)) := by
    intro m hm
    rw [he, rescale]
    exact profile_upper hm (ha m) (hp m)
  have ht := optimal_bias_limit ha hu
  have htilt : Tendsto (fun m => tilt (a m)) atTop (𝓝 (tilt peak)) := by
    have hca : Continuous heads := by unfold heads; fun_prop
    have hcb : Continuous tails := by unfold tails; fun_prop
    obtain ⟨h1,h2⟩ := pos peak_mem
    exact (((hcb.tendsto _ |>.comp ht).log h2.ne').sub
      ((hca.tendsto _ |>.comp ht).log h1.ne')).div_const 2
  have hlo := (cost_asymptotic htilt).1.const_mul (geom peak)
  have hhi := (cost_asymptotic (tendsto_const_nhds (x := tilt peak))).1.const_mul (geom peak)
  apply hlo.squeeze' hhi
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h := (hu m hm).trans (mul_le_mul_of_nonneg_right (geom_max (ha m))
      (cost_mem m (tilt (a m))).1.le)
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    linarith only [mul_le_mul_of_nonneg_left (profile_lower hm) (Nat.cast_nonneg (α := ℝ) m)]

theorem normalized_limit :
    Tendsto (fun m : ℕ => 2^m * G m) atTop (𝓝 (geom peak)) := by
  have hd := first_order.div_atTop tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x := geom peak) |>.sub hd
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hn : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end MatchingRate

#print axioms MatchingRate.attained
#print axioms MatchingRate.optimal_bias_limit
#print axioms MatchingRate.coefficient_pos
#print axioms MatchingRate.first_order
#print axioms MatchingRate.normalized_limit
