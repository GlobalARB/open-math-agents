import research.games.BetaLimit
import research.games.BetaWaiting

/-!
# The constant term in Sawin's large-prior regime

The numerical estimate about 1.095 in the second answer to MathOverflow
464842 has an algebraic limit. The bounds below apply at finite horizons
and give convergence along every sequence with n²/a tending to zero.
-/

namespace BetaGame
noncomputable section
open Filter Topology

theorem second_upper (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 2≤n) :
    1/2+shift - 64*(1/(n:ℝ)) - 52*((n:ℝ)^2/a) ≤ (n:ℝ)/2-(cutoff n a-a) := by
  let e := 32*(1/(n:ℝ)) + 26*((n:ℝ)^2/a)
  by_cases he1 : e ≤ 1/2
  · have he0 : 0≤e := by unfold e; positivity
    have he : 26*(n:ℝ)^2≤e*a := by
      rw [← div_le_iff₀ ha,mul_div_assoc]
      exact le_add_of_nonneg_left (by positivity)
    have hnr : (2:ℝ)≤n := by exact_mod_cast hn
    have hlarge : 6*(n:ℝ)≤a := by
      nlinarith [mul_le_mul_of_nonneg_right he1 ha.le]
    have hk : 16≤((n:ℝ)-1)*e := by
      have h1 : 32/(n:ℝ)≤e := by
        unfold e
        rw [show 32*(1/(n:ℝ))=32/(n:ℝ) by ring]
        exact le_add_of_nonneg_right (by positivity)
      have h2 := (div_le_iff₀ (show 0<(n:ℝ) by positivity)).mp h1
      nlinarith
    let b := a+(((n:ℝ)-1)/2-shift+2*e)
    have hb : 0<b := by unfold b; linarith [shift_small.2]
    have hw : 1<ratio n a b := by
      have hh : b-a=((n:ℝ)-1)/2-shift+2*e := by unfold b; ring
      cases n with
      | zero => omega
      | succ k =>
        push_cast at he hk hlarge hh
        exact wait_sharp k ha hlarge he0 he1 he (by linarith) (by linarith)
    have hh : cutoff n a < b := by
      by_contra! h
      linarith [(ratio_eq_iff_cutoff n ha hb (by omega)).mpr h]
    unfold b e at hh
    linarith
  unfold e at he1
  linarith [cutoff_upper n ha (by omega),shift_small.2]

theorem second_lower (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 0<n)
    (h : 4*((n:ℝ)-1)≤a) :
    (n:ℝ)/2-(cutoff n a-a) ≤ 1/2+shift + 2*((n:ℝ)^2/a) := by
  let b := a + (((n:ℝ)-1)/2 - shift - 2*(n:ℝ)^2/a)
  by_cases hb : 0<b
  · have he := (ratio_eq_iff_cutoff n ha hb hn).mp
      (bet_sharp n ha hb h (by unfold b; linarith))
    unfold b at he
    rw [mul_div_assoc 2 ((n:ℝ)^2)] at he
    linarith
  unfold b at hb
  rw [mul_div_assoc 2 ((n:ℝ)^2)] at hb
  linarith [cutoff_pos n ha hn]

/-- The exact limiting intercept is 1/2+1/(2(1-r³)) = 1.09574394…,
where r is the positive root of r³+r²+r=1. -/
theorem second_order {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2/a n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/2 - (cutoff n (a n)-a n)) atTop (𝓝 (1/2+shift)) := by
  have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hlo : Tendsto (fun n : ℕ => 1/2+shift - 64*(1/(n:ℝ)) - 52*((n:ℝ)^2/a n))
      atTop (𝓝 (1/2+shift)) := by
    simpa using ((tendsto_const_nhds (x:=1/2+shift)).sub
      (h1.const_mul 64)).sub (h.const_mul 52)
  have hup : Tendsto (fun n : ℕ => 1/2+shift + 2*((n:ℝ)^2/a n))
      atTop (𝓝 (1/2+shift)) := by
    simpa using (tendsto_const_nhds (x:=1/2+shift)).add (h.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact second_upper n (ha n) hn
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/4 by norm_num))] with n hn hn'
  have hs : (n:ℝ)^2 ≤ 1/4*a n := (div_le_iff₀ (ha n)).mp hn'.le
  exact second_lower n (ha n) hn (by nlinarith [sq_nonneg ((n:ℝ)-1/2)])

#print axioms second_order
end
end BetaGame
