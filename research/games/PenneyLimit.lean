import research.games.PenneyBalancedBoundary
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

namespace Penney.Q27Density
open Filter Topology
open Penney.BalancedBoundary
noncomputable section

/-- Passing the nestedness of finite masks to their limiting densities. -/
theorem antitone_limits (g : ℕ → ℕ → ℝ) (γ : ℕ → ℝ)
    (hfixed : ∀ K, Tendsto (g K) atTop (𝓝 (γ K)))
    (hstep : ∀ K, ∀ᶠ n in atTop, g (K+1) n ≤ g K n) : Antitone γ :=
  antitone_nat_of_succ_le fun K => le_of_tendsto_of_tendsto (hfixed (K+1)) (hfixed K) (hstep K)

/-- Passing from finite endpoint masks to the untruncated event, with error uniform
after the cutoff is fixed. The error sequence may account for very long borders. -/
theorem truncation_density (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (γ e : ℕ → ℝ) (C L : ℝ)
    (hfixed : ∀ K, Tendsto (g K) atTop (𝓝 (γ K))) (hmono : Antitone γ)
    (hlower : ∀ᶠ K in atTop, L ≤ γ K) (hv : Tendsto e atTop (𝓝 0))
    (htail : ∀ᶠ K in atTop, ∀ᶠ n in atTop, |f n-g K n| ≤ C*(1/2:ℝ)^K+e n) :
    L ≤ ⨅ K, γ K ∧ Tendsto f atTop (𝓝 (⨅ K, γ K)) := by
  have hlo (k : ℕ) : L ≤ γ k := by
    obtain ⟨j,hl,hj⟩ := (hlower.and (eventually_ge_atTop k)).exists
    exact hl.trans (hmono hj)
  have hB : BddBelow (Set.range γ) := ⟨L,by rintro _ ⟨k,rfl⟩; exact hlo k⟩
  have hlim := tendsto_atTop_ciInf hmono hB
  refine ⟨le_ciInf hlo,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hpos : 0<δ/4 := by linarith
  have hgeo : Tendsto (fun K : ℕ => C*(1/2:ℝ)^K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).const_mul C
  obtain ⟨K,hK,hgeoK,hlK⟩ :=
    (htail.and ((hgeo.eventually_lt_const hpos).and ((Metric.tendsto_nhds.mp hlim) _ hpos))).exists
  filter_upwards [hK,(Metric.tendsto_nhds.mp (hfixed K)) _ hpos,hv.eventually_lt_const hpos]
    with n hn hg he
  simp only [Real.dist_eq] at hg hlK ⊢
  have h1 := abs_sub_le (f n) (g K n) (γ K)
  have h2 := abs_sub_le (f n) (γ K) (⨅ k,γ k)
  linarith

private theorem floorQuarter_tendsto : Tendsto (fun n : ℕ => n/4) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop (4*K)] with n hn
  omega

private theorem floorQuarter_exp :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(1/2:ℝ)^(n/4)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).comp floorQuarter_tendsto
  have h' := h.const_mul 64
  simp only [mul_zero,Function.comp_apply] at h'
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h'
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hq : n ≤ 8*(n/4) := by omega
  have hr : (n:ℝ) ≤ 8*(n/4:ℕ) := by exact_mod_cast hq
  have hh : (n:ℝ)^2 ≤ 64*(n/4:ℕ)^2 := by
    nlinarith [sq_nonneg (n:ℝ),mul_self_le_mul_self (by positivity) hr]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (by positivity : 0≤(1/2:ℝ)^(n/4))

/-- For all proper borders longer than n/4, the unconditional geometric tail
still vanishes after division by the balanced-pair probability. -/
theorem long_border_limit :
    Tendsto (fun n : ℕ => 4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n) atTop (𝓝 0) := by
  have hnum : Tendsto (fun n : ℕ => 4*(n:ℝ)*Real.sqrt n*(1/2:ℝ)^(n/4)) atTop (𝓝 0) := by
    have hh := floorQuarter_exp.const_mul 4
    simp only [mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hh
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hs : Real.sqrt n ≤ n := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n:ℝ),
        mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hn']
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ)≤4*n)
    nlinarith only [mul_le_mul_of_nonneg_right hmul (by positivity : 0≤(1/2:ℝ)^(n/4))]
  have hratio := hnum.div central_limit (by positivity)
  simp only [zero_div] at hratio
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  change (4*(n:ℝ)*Real.sqrt n*(1/2:ℝ)^(n/4))/(Real.sqrt n*centralMass n)=_
  field_simp

/-- Wallis gives the leading scale for the family size from its balanced density. -/
theorem family_asymptotic (a : ℕ → ℕ) {d : ℝ}
    (h : Tendsto (fun n => (a n:ℝ)/(n.centralBinom:ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (a n:ℝ)/((4:ℝ)^n/Real.sqrt n)) atTop (𝓝 (d/Real.sqrt Real.pi)) := by
  have hh := h.mul central_limit
  simp only [one_div,← div_eq_mul_inv] at hh
  apply hh.congr
  intro n
  change ((a n:ℝ)/n.centralBinom)*(Real.sqrt n*((n.centralBinom:ℝ)/(4:ℝ)^n))=_
  have hpos : 0<(n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  field_simp

def markerLower : ℝ := (1/2:ℝ)^24*(1-4/2048)

theorem markerLower_pos : 0<markerLower := by norm_num [markerLower]

/-- The density is on the balanced slice. In the unconditioned word count it
contributes a positive multiple of 4^n/sqrt(n), including the explicit lower bound. -/
theorem marker_asymptotic (a : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (γ : ℕ → ℝ) (C : ℝ)
    (hfixed : ∀ K, Tendsto (g K) atTop (𝓝 (γ K))) (hmono : Antitone γ)
    (hlower : ∀ᶠ K in atTop, markerLower ≤ γ K)
    (htail : ∀ᶠ K in atTop, ∀ᶠ n in atTop,
      |(a n:ℝ)/n.centralBinom - g K n| ≤ C*(1/2:ℝ)^K+
        4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n) :
    ∃ c : ℝ, 0<c ∧ markerLower/Real.sqrt Real.pi ≤ c ∧
      Tendsto (fun n : ℕ => (a n:ℝ)/((4:ℝ)^n/Real.sqrt n)) atTop (𝓝 c) := by
  obtain ⟨hlo,hl⟩ := truncation_density _ g γ _ C markerLower hfixed hmono hlower long_border_limit htail
  have hpi : 0<Real.sqrt Real.pi := by positivity
  exact ⟨(⨅ K,γ K)/Real.sqrt Real.pi,div_pos (markerLower_pos.trans_le hlo) hpi,
    div_le_div_of_nonneg_right hlo hpi.le,family_asymptotic a hl⟩

#print axioms truncation_density
#print axioms long_border_limit
#print axioms marker_asymptotic
end
end Penney.Q27Density
