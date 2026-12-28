import research.games.BetaInverse
import research.games.BetaSecond

/-!
# Finite-size correction to the intercept

At a point (a,b) on the cutoff curve, both the first-parameter and the
second-parameter descriptions apply. For a ≥ 16 n³ the discrepancy of the
intercept from its limit has order 1/n, with explicit two-sided constants.
-/

namespace BetaGame
noncomputable section

private theorem displaced (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 2≤n)
    (hlarge : 8*((n:ℝ)-1)≤a) :
    ((n:ℝ)-1)/2 - shift + 1/(4*(n:ℝ)) - 2*(n:ℝ)^2/a ≤ cutoff n a-a := by
  let η := 1/(4*(n:ℝ))
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have he0 : 0≤η := by unfold η; positivity
  have he1 : η≤1/4 := (div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr (by linarith)
  have he2 : (n:ℝ)*η ≤ 1/4 := by unfold η; apply le_of_eq; field_simp
  let b := a+(((n:ℝ)-1)/2-shift+η-2*(n:ℝ)^2/a)
  have hb' : ((n:ℝ)-1)/2 - shift + 1/(4*(n:ℝ)) - 2*(n:ℝ)^2/a = b-a := by
    unfold b η; ring
  rw [hb']
  by_cases hb : 0<b
  · have hp := ratio_profile_upper n ha hb (by linarith) he0 he1 he2 (Or.inl hlarge)
      0 (by unfold b; push_cast; linarith)
    rw [profile_zero,mul_zero,Real.exp_zero] at hp
    have he := (ratio_eq_iff_cutoff n ha hb (by omega)).mp (hp.antisymm (ratio_ge_one _ _ _))
    linarith
  linarith [cutoff_pos n ha (by omega)]

theorem intercept_bounds (n : ℕ) {a : ℝ} (hn : 2≤n)
    (h : 16*(n:ℝ)^3 ≤ a) :
    let b := cutoff n a
    AlphaCut n b a ∧ (n:ℝ)^3 ≤ b ∧
    1/(8*(n:ℝ)) ≤ (1/2+shift) - (a-b+n/2) ∧
    (1/2+shift) - (a-b+n/2) ≤ 68/(n:ℝ) := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have ha : 0<a := lt_of_lt_of_le (by positivity) h
  have hp : 0<(n:ℝ) := by positivity
  have hpow : (n:ℝ) ≤ (n:ℝ)^3 := by
    simpa using (pow_le_pow_right₀ (show 1≤(n:ℝ) by linarith) (show (1:ℕ)≤3 by decide))
  have hl : 8*((n:ℝ)-1)≤a := by linarith
  have h1 := displaced n ha hn hl
  have h2 := second_upper n ha hn
  have h3 : (n:ℝ)^2/a ≤ 1/(16*(n:ℝ)) := by
    field_simp
    linarith
  rw [mul_div_assoc 2 ((n:ℝ)^2)] at h1
  have h4 : 1/(16*(n:ℝ)) ≤ 1/16 := by gcongr; linarith
  rw [show (1:ℝ)/(16*n)=1/16*(1/n) by ring] at h3
  rw [show (1:ℝ)/(4*n)=1/4*(1/n) by ring] at h1
  rw [show (1:ℝ)/(16*n)=1/16*(1/n) by ring] at h4
  have hn0 : 0<(1:ℝ)/n := by positivity
  dsimp only
  refine ⟨inverse_cutoff n ha (by omega),?_,?_,?_⟩
  · linarith [shift_small.2]
  · rw [show (1:ℝ)/(8*n)=1/8*(1/n) by ring]
    linarith
  · rw [show (68:ℝ)/n=68*(1/n) by ring]
    linarith

/-- The O(1/(b n)) remainder suggested by the numerical answer to
MathOverflow 464842 fails, regardless of the proposed constant term. -/
theorem rate_fails (c K M : ℝ) :
    ∃ (n : ℕ) (a b : ℝ), M<n ∧ M<b ∧ AlphaCut n b a ∧
      K/(b*n) < |a-b+n/2-c| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 2 M) (max (8*K) (69/(1/2+shift-c))))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  obtain ⟨hn2,hm⟩ := max_lt_iff.mp h1
  obtain ⟨hk,hc⟩ := max_lt_iff.mp h2
  have hp : 0<(n:ℝ) := by linarith
  have hn' : 2≤n := by exact_mod_cast hn2.le
  let a := 16*(n:ℝ)^3
  let b := cutoff n a
  obtain ⟨hi,hb,hl,hu⟩ := intercept_bounds n (a:=a) hn' le_rfl
  change (n:ℝ)^3 ≤ b at hb
  change 1/(8*(n:ℝ)) ≤ (1/2+shift) - (a-b+n/2) at hl
  change (1/2+shift) - (a-b+n/2) ≤ 68/(n:ℝ) at hu
  have hnb : (n:ℝ) ≤ b := le_trans (by
    simpa using (pow_le_pow_right₀ (show 1≤(n:ℝ) by linarith) (show (1:ℕ)≤3 by decide))) hb
  have hb' : 0<b := hp.trans_le hnb
  refine ⟨n,a,b,hm,hm.trans_le hnb,hi,?_⟩
  have hs : K/(b*n) < 1/(8*(n:ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right (hk.trans_le hnb) hp]
  apply hs.trans_le
  rcases le_total (1/2+shift) c with h|h
  · apply le_trans _ (neg_le_abs _)
    linarith
  rcases h.eq_or_lt with h|h
  · apply le_trans _ (neg_le_abs _)
    linarith
  have hm' : 69/(n:ℝ)<1/2+shift-c :=
    (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ (show 0<1/2+shift-c by linarith)).mp hc])
  apply le_trans _ (le_abs_self _)
  rw [show (1:ℝ)/(8*n)=(69:ℝ)/n-68/n-7/8*(1/n) by ring]
  linarith [show 0<(1:ℝ)/n by positivity]

#print axioms intercept_bounds
#print axioms rate_fails
end
end BetaGame
