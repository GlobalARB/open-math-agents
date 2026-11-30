import research.games.PenneySingleBorderEdges
import research.games.PenneyFamilyTail
import research.games.PenneyLimit
import research.games.PenneyTailEstimate

namespace Penney.SingleBorderFamily
open Filter Topology Finset BoundaryLaw Q27MarkerCount
noncomputable section

private def cutoffRatio (K n : ℕ) : ℝ :=
  ((familyAt n K).card : ℝ) / n.centralBinom

private def edgeDensity (K : ℕ) : ℝ :=
  ((allowedEdges K pBits qBits).card : ℝ) * (1 / 2 : ℝ) ^ (4 * K)

private theorem fixed_cutoff (K : ℕ) (hK : 6 ≤ K) :
    Tendsto (cutoffRatio K) atTop (𝓝 (edgeDensity K)) := by
  apply (boundary_ratio_limit (allowedEdges K pBits qBits)).congr'
  filter_upwards [eventually_ge_atTop (2 * K)] with n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = K + (t + K) := ⟨n - 2*K, by omega⟩
  have he : familyAt (K + (t + K)) K = balancedAt (allowedEdges K pBits qBits) t := by
    ext z
    obtain ⟨⟨e,u⟩, rfl⟩ := (splitPair K t).surjective z
    simp only [balancedAt, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    exact encoded_familyAt hK e u
  simp only [boundaryRatio, cutoffRatio, he]
  exact congrArg (fun s => ((balancedAt (allowedEdges K pBits qBits) s).card : ℝ) /
    (K + (t + K)).centralBinom) (by omega)

/-- The six-bit marker family has a positive limiting coefficient on the
scale 4^n / sqrt n for ordered pairs of length-n words. -/
theorem family_density :
    ∃ c : ℝ, 0 < c ∧ Q27Density.markerLower / Real.sqrt Real.pi ≤ c ∧
      Tendsto (fun n : ℕ => ((family n).card : ℝ) / ((4 : ℝ)^n / Real.sqrt n))
        atTop (𝓝 c) := by
  let g := fun K => cutoffRatio (K + 12)
  let γ := fun K => edgeDensity (K + 12)
  have hfixed (K : ℕ) : Tendsto (g K) atTop (𝓝 (γ K)) := fixed_cutoff _ (by omega)
  apply Q27Density.marker_asymptotic (fun n => (family n).card) g γ 8 hfixed
  · apply Q27Density.antitone_limits _ _ hfixed
    intro K
    apply Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (familyAt_antitone n (show K + 12 ≤ K + 1 + 12 by omega))
  · exact Eventually.of_forall fun K => fair_edge_density (K + 12) (by omega) pBits qBits
  · apply Eventually.of_forall
    intro K
    filter_upwards [eventually_ge_atTop 1] with n hn
    have gap := Q27Tail.truncation_gap (family n) (familyAt n (K + 12)) _
      (FamilyTail.middle n) (family_subset_familyAt ..) (FamilyTail.cover n (K + 12))
      (fun j hj => FamilyTail.middle_ratio (by have := (mem_Icc.mp hj).2; omega) hn)
      (GlobalARB.PenneyWindow.longPairs_card n (n / 4) (by omega))
    exact gap.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show K ≤ K + 12 by omega))
      (by norm_num)) _)

/-- The coefficient of any convergent family of equal-weight ordered pairs is
at most 1/sqrt(pi), below the literal coefficient one in Problem 27. -/
theorem balanced_coefficient_bound (A : (n : ℕ) → Finset (W n × W n))
    (balanced : ∀ n, ∀ z ∈ A n, BoundaryFibers.ones z.1 = BoundaryFibers.ones z.2)
    {c : ℝ} (hc : Tendsto (fun n : ℕ => ((A n).card : ℝ) / ((4 : ℝ)^n / Real.sqrt n))
      atTop (𝓝 c)) : c ≤ 1 / Real.sqrt Real.pi ∧ 1 / Real.sqrt Real.pi < 1 := by
  have hcentral := Q27Density.family_asymptotic Nat.centralBinom (d := 1) (by
    simp [Nat.ne_of_gt (Nat.centralBinom_pos _)])
  constructor
  · apply le_of_tendsto_of_tendsto hc hcentral
    apply Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    have subset : A n ⊆ univ.filter (fun z : W n × W n =>
        BoundaryFibers.ones z.1 + (n - BoundaryFibers.ones z.2) = n) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, by rw [balanced n z hz]; have := BoundaryFibers.ones_le z.2; omega⟩
    have bound := card_le_card subset
    rw [BoundaryFibers.innerFiber] at bound
    exact_mod_cast bound
  · apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt Real.pi)).2
    rw [one_mul, ← not_le, Real.sqrt_le_one]
    linarith [Real.two_le_pi]

/-- Both the bijection on first-hit histories and the half-probability law
hold for every member of the family whose cardinality appears in family_density. -/
theorem member_symmetry {n : ℕ} {z : W n × W n} (hn : 12 ≤ n) (hz : z ∈ family n) :
    let x := word z.1
    let y := word z.2
    ¬WordRace.PropertyR x y ∧ (¬∃ a b, x = a ++ b ∧ y = b ++ a) ∧
      (∃ f : {u // WordRace.First x y u} ≃ {u // WordRace.First y x u},
        ∀ u, (f u).val.length = u.val.length ∧ (f u).val.count true = u.val.count true) ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
        Q24.Race.win p (WordRace.ones x) (WordRace.ones y) = 1/2 := by
  obtain ⟨hx, hy⟩ := member_singleBorders (by omega) hz
  have hw := (mem_familyAt.mp hz).1
  obtain ⟨hr, he⟩ := member_outside hn hz
  exact ⟨hr, he, ⟨WordRace.allWinningWordsBijection hx hy (by simp) hw (by decide) (by decide),
    WordRace.preserves hx hy (by simp) hw (by decide) (by decide)⟩,
    member_win_half (by omega) hz⟩

#print axioms member_symmetry
#print axioms family_density
#print axioms balanced_coefficient_bound
end
end Penney.SingleBorderFamily
