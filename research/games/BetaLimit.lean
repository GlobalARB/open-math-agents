import research.games.BetaSlope
import research.games.BetaCutoff
import Mathlib.Analysis.SpecificLimits.Basic

namespace BetaGame
noncomputable section
open Filter Topology

theorem cutoff_pos (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 0<n) : 0 < cutoff n a := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n => exact (cutoff_spec n ha).1

theorem cutoff_upper (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 0<n) :
    cutoff n a-a ≤ ((n:ℝ)-1)/2 := by
  have he := (ratio_eq_iff_cutoff n ha (cutoff_pos n ha hn) hn).mpr le_rfl
  by_contra! h
  linarith [wait_above n ha (cutoff_pos n ha hn) hn h]

theorem cutoff_lower (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 0<n) (h : 4*((n:ℝ)-1)≤a) :
    ((n:ℝ)-1)/2 - 1 - 2*(n:ℝ)^2/a ≤ cutoff n a-a := by
  let b := a + (((n:ℝ)-1)/2 - 1 - 2*(n:ℝ)^2/a)
  change _ ≤ cutoff n a-a
  by_cases hb : 0<b
  · have he := (ratio_eq_iff_cutoff n ha hb hn).mp
      (bet_below n ha hb h (by unfold b; linarith))
    unfold b at he
    linarith
  unfold b at hb
  linarith [cutoff_pos n ha hn]

/-- Will Sawin's large-prior regime on MathOverflow, question 464842.
The critical excess of the second shape parameter over the first,
divided by the horizon, converges to one half. -/
theorem slope {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto (fun n : ℕ => (n:ℝ)/a n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (cutoff n (a n)-a n)/(n:ℝ)) atTop (𝓝 (1/2)) := by
  have hl : Tendsto (fun n : ℕ => (1:ℝ)/2-(3/2)*(1/(n:ℝ))-2*((n:ℝ)/a n))
      atTop (𝓝 (1/2)) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)/2)).sub
      (h1.const_mul (3/2))).sub (h.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (gt_mem_nhds
        (show (0:ℝ) < 1/4 by norm_num))] with n hn hn'
    have hp : 0<(n:ℝ) := by positivity
    have hs : (n:ℝ) ≤ 1/4*a n := (div_le_iff₀ (ha n)).mp hn'.le
    have hh := cutoff_lower n (ha n) hn (by linarith)
    apply le_trans _ (div_le_div_of_nonneg_right hh hp.le)
    have ha' := ha n
    apply le_of_eq
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ))]
    linarith [cutoff_upper n (ha n) hn]

#print axioms ratio_eq_iff_cutoff
#print axioms slope
end
end BetaGame
