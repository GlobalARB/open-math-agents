import research.games.TwoBasketsLower
import research.games.TwoBasketsUpper

/-!
# The value of choosing the basket after play

For all sufficiently large horizons, the advantage over taking a basket
designated in advance lies between explicit positive multiples of n^(4/3).
Both optima are over legal online policies, and both are attained.
-/

namespace TwoBaskets
noncomputable section

/-- The optimal expected payout when the player takes the richer basket. -/
def gameValue (n : ℕ) : ℝ := sSup (Set.range (fun P : Policy n => mean (payoff P)))

theorem gameValue_attained (n : ℕ) :
    IsGreatest (Set.range (fun P : Policy n => mean (payoff P))) (gameValue n) := by
  let P₀ : Policy n := ⟨fun _ i => i, fun _ => Function.bijective_id, by intros; rfl⟩
  have : Finite (Policy n) := Finite.of_injective (fun P : Policy n => P.coin) (by
    rintro ⟨a,ha,ua⟩ ⟨b,hb,ub⟩ h
    change a=b at h
    subst b
    rfl)
  let S := Set.range (fun P : Policy n => mean (payoff P))
  have hf : S.Finite := Set.finite_range _
  have hne : S.Nonempty := ⟨_,P₀,rfl⟩
  obtain ⟨v,hv,hbest⟩ := Set.exists_max_image S id hf hne
  have hmax : IsGreatest S v := ⟨hv, fun w hw => hbest w hw⟩
  change IsGreatest S (sSup S)
  rw [hmax.csSup_eq]
  exact hmax

/-- The precommitted optimum and the order of the additional reward. -/
theorem two_baskets (n : ℕ) (large : 1024^3 ≤ n) :
    IsGreatest {v : ℝ | ∃ P : Policy n, v = mean (Lower.fixedPay P)} ((3*(n:ℝ)^2+n)/8) ∧
    (1/1024:ℝ)*(n:ℝ)^((4:ℝ)/3) ≤ gameValue n - (3*(n:ℝ)^2+n)/8 ∧
    gameValue n - (3*(n:ℝ)^2+n)/8 ≤ 130*(n:ℝ)^((4:ℝ)/3) := by
  have hmax := gameValue_attained n
  refine ⟨Lower.precommit_optimal n (by omega), ?_, ?_⟩
  · obtain ⟨P,hP⟩ := Lower.strategy_lower n large
    exact hP.trans (sub_le_sub (hmax.2 ⟨P,rfl⟩) le_rfl)
  · obtain ⟨P,hP⟩ := hmax.1
    rw [← hP]
    exact Upper.upper P (by omega)

#print axioms gameValue_attained
#print axioms two_baskets

end
end TwoBaskets
