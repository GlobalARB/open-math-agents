import research.games.PenneyBalancedBoundary
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

namespace Penney.Q27Tail
open Finset Penney.BalancedBoundary
noncomputable section

/-- Sum of all middle-border rates beyond a cutoff, including the empty interval. -/
theorem geometric_middle (K n : ℕ) :
    (∑ j ∈ Icc (K+1) (n/4), (1/2:ℝ)^j) ≤ (1/2:ℝ)^K := by
  have he : Icc (K+1) (n/4) = Ico (K+1) (n/4+1) := by ext j; simp
  rw [he]
  have hh := geom_sum_Ico_le_of_lt_one (m:=K+1) (n:=n/4+1)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  exact hh.trans_eq (by rw [pow_succ]; ring)

/-- The direct word count for borders longer than n/4, expressed on the balanced slice. -/
theorem high_ratio {n h : ℕ} (hh : h ≤ n*(4*2^(2*n-n/4))) :
    (h:ℝ)/n.centralBinom ≤ 4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n := by
  have hn : n/4 ≤ 2*n := by omega
  have eqpow : (2:ℝ)^(2*n-n/4)*2^(n/4)=(4:ℝ)^n := by
    rw [← pow_add,Nat.sub_add_cancel hn,pow_mul]
    norm_num
  have he : (2:ℝ)^(2*n-n/4)=(4:ℝ)^n/2^(n/4) :=
    (eq_div_iff (by positivity)).mpr eqpow
  calc
    _ ≤ ((n:ℝ)*(4*2^(2*n-n/4)))/n.centralBinom :=
      div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)
    _ = _ := by
      rw [he,one_div_pow,centralMass]
      field_simp

/-- Cardinal form, independent of how the middle and high events were represented. -/
theorem aggregate_counts {K n lo hi : ℕ} (m : ℕ → ℕ)
    (hcover : lo ≤ (∑ j ∈ Icc (K+1) (n/4), m j) + hi)
    (hm : ∀ j ∈ Icc (K+1) (n/4), (m j:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^j)
    (hh : hi ≤ n*(4*2^(2*n-n/4))) :
    (lo:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^K +
      4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n := by
  have hl : (lo:ℝ) ≤ (∑ j ∈ Icc (K+1) (n/4), (m j:ℝ))+hi := by exact_mod_cast hcover
  have hmid : (∑ j ∈ Icc (K+1) (n/4), (m j:ℝ)/n.centralBinom) ≤ 8*(1/2:ℝ)^K := by
    apply (Finset.sum_le_sum hm).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric_middle K n) (by norm_num)
  have hlower := div_le_div_of_nonneg_right hl (Nat.cast_nonneg n.centralBinom)
  rw [add_div,Finset.sum_div] at hlower
  exact hlower.trans (add_le_add hmid (high_ratio hh))

/-- A cover by literal sets of finite outcomes. The sets for different lengths
and the long-border set may intersect. -/
theorem tail_of_cover {α} [DecidableEq α] {K n : ℕ}
    (omitted high : Finset α) (mid : ℕ → Finset α)
    (hc : omitted ⊆ (Icc (K+1) (n/4)).biUnion mid ∪ high)
    (hm : ∀ j ∈ Icc (K+1) (n/4), ((mid j).card:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^j)
    (hh : high.card ≤ n*(4*2^(2*n-n/4))) :
    (omitted.card:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^K +
      4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n := by
  apply aggregate_counts (fun j => (mid j).card) _ hm hh
  exact (Finset.card_le_card hc).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right Finset.card_biUnion_le _))

/-- Symmetric-error version for a nested finite truncation, directly consumable
by the density limit theorem. -/
theorem truncation_gap {α} [DecidableEq α] {K n : ℕ}
    (full trunc high : Finset α) (mid : ℕ → Finset α) (hsub : full ⊆ trunc)
    (hc : trunc \ full ⊆ (Icc (K+1) (n/4)).biUnion mid ∪ high)
    (hm : ∀ j ∈ Icc (K+1) (n/4), ((mid j).card:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^j)
    (hh : high.card ≤ n*(4*2^(2*n-n/4))) :
    |(full.card:ℝ)/n.centralBinom - (trunc.card:ℝ)/n.centralBinom| ≤ 8*(1/2:ℝ)^K +
      4*(n:ℝ)*(1/2:ℝ)^(n/4)/centralMass n := by
  have hl : ((trunc \ full).card:ℝ)+full.card=trunc.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hs : (full.card:ℝ)≤trunc.card := by exact_mod_cast Finset.card_le_card hsub
  rw [← sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg (Nat.cast_nonneg n.centralBinom)]
  rw [show -((full.card:ℝ)-trunc.card)=((trunc \ full).card:ℝ) by linarith]
  exact tail_of_cover _ high mid hc hm hh

#print axioms geometric_middle
#print axioms high_ratio
#print axioms tail_of_cover
#print axioms truncation_gap
end
end Penney.Q27Tail
