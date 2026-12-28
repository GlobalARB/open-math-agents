import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Data.List.Forall2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp spread comparisons for heterogeneous coin races

An extension of the coin game in MathOverflow 409374. A round has scores
-1, 0, +1 and nonnegative drift. Larger symmetric noise at fixed drift
lowers the expected payoff of a race exactly for the odd payoffs which
are discretely concave on the nonnegative integers.

We work with finite lists and exact transition probabilities throughout.
-/

noncomputable section

namespace CoinRace

/-- The probabilities of +1, -1 and 0 are respectively d+b, b and 1-d-2b. -/
structure Round where
  d : ℝ
  b : ℝ
  hd : 0 ≤ d
  hb : 0 ≤ b
  hc : 0 ≤ 1 - d - 2*b

abbrev Payoff := ℤ → ℝ

def step (r : Round) (f : Payoff) (z : ℤ) : ℝ :=
  (r.d + r.b) * f (z + 1) + r.b * f (z - 1) + (1 - r.d - 2*r.b) * f z

/-- Expected terminal payout for a sequence of independent rounds starting at z. -/
def play : List Round → Payoff → Payoff
  | [], f => f
  | r :: rs, f => step r (play rs f)

def Spread (r s : Round) : Prop := r.d = s.d ∧ r.b ≤ s.b

def curvature (f : Payoff) (z : ℤ) : ℝ := 2*f z - f (z+1) - f (z-1)

def ConcaveRight (f : Payoff) : Prop := ∀ z : ℤ, 0 ≤ z → 0 ≤ curvature f z

def NoiseDecreases (f : Payoff) : Prop :=
  ∀ rs ss : List Round, List.Forall₂ Spread rs ss → play ss f 0 ≤ play rs f 0

private def both (f : Payoff) (z : ℤ) : ℝ := f (z + 1) + f (z - 1)

private lemma step_comm (r s : Round) (f : Payoff) :
    step r (step s f) = step s (step r f) := by
  funext z
  unfold step
  rw [add_sub_cancel_right, sub_add_cancel]
  ring_nf

private lemma play_step (rs : List Round) (r : Round) (f : Payoff) :
    play rs (step r f) = step r (play rs f) := by
  induction rs with
  | nil => rfl
  | cons s ss ih => rw [play, play, ih, step_comm]

private lemma play_append (rs ss : List Round) (f : Payoff) :
    play (rs ++ ss) f = play rs (play ss f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.cons_append, play, play, ih]

private lemma play_both (rs : List Round) (f : Payoff) :
    play rs (both f) = both (play rs f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [play, play, ih]
    funext z
    unfold step both
    ring_nf

private lemma play_curvature (rs : List Round) (f : Payoff) :
    play rs (curvature f) = curvature (play rs f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [play, play, ih]
    funext z
    unfold step curvature
    ring_nf

private lemma odd_both {f : Payoff} (h : Function.Odd f) : Function.Odd (both f) := by
  intro z
  unfold both
  rw [show -z + 1 = -(z-1) by omega, show -z - 1 = -(z+1) by omega, h, h]
  ring_nf

private lemma odd_curvature {f : Payoff} (h : Function.Odd f) : Function.Odd (curvature f) := by
  intro z
  unfold curvature
  rw [show -z + 1 = -(z-1) by omega, show -z - 1 = -(z+1) by omega, h, h, h]
  ring_nf

/-- Reflection inequality. The law of every such walk puts at least as much
mass at any positive integer as at its negative, even for nonidentical rounds. -/
theorem reflection (rs : List Round) (f : Payoff) (ho : Function.Odd f)
    (hn : ∀ z : ℤ, 0 ≤ z → 0 ≤ f z) (z : ℤ) (hz : 0 ≤ z) : 0 ≤ play rs f z := by
  induction rs generalizing f z with
  | nil => exact hn z hz
  | cons r rs ih =>
    have hboth : ∀ w : ℤ, 0 ≤ w → 0 ≤ both f w := by
      intro w hw
      unfold both
      by_cases h : w = 0
      · subst w
        rw [zero_add, zero_sub, ho]
        simp
      exact add_nonneg (hn _ (by omega)) (hn _ (by omega))
    have hsum := ih _ (odd_both ho) hboth z hz
    rw [play_both] at hsum
    unfold both at hsum
    rw [play, step]
    have h1 := mul_nonneg r.hd (ih f ho hn (z+1) (by omega))
    have h2 := mul_nonneg r.hb hsum
    have h3 := mul_nonneg r.hc (ih f ho hn z hz)
    linarith only [h1, h2, h3]

/-- The exact effect of a change in one round's noise. -/
theorem spread_identity (r s : Round) (rs : List Round) (f : Payoff) (h : r.d = s.d) :
    play (r :: rs) f 0 - play (s :: rs) f 0 =
      (s.b - r.b) * play rs (curvature f) 0 := by
  rw [play, play, play_curvature]
  unfold curvature step
  rw [h]
  ring_nf

theorem noise_decreases_of_concave {f : Payoff} (ho : Function.Odd f)
    (hc : ConcaveRight f) : NoiseDecreases f := by
  intro rs ss h
  suffices ∀ pre : List Round, play (pre ++ ss) f 0 ≤ play (pre ++ rs) f 0 by
    simpa using this []
  induction h with
  | nil => exact fun _ => le_rfl
  | @cons r s rs ss hrs _ ih =>
    intro pre
    calc
      _ ≤ play (pre ++ s :: rs) f 0 := by
        simpa using ih (pre ++ [s])
      _ ≤ _ := by
        rw [play_append, play_append, play, play, play_step, play_step,
          ← play_append, ← sub_nonneg]
        exact (spread_identity r s (pre ++ rs) f hrs.1).ge.trans'
          (mul_nonneg (sub_nonneg.mpr hrs.2)
            (reflection _ _ (odd_curvature ho) hc 0 le_rfl))

private def up : Round := ⟨1, 0, by norm_num, le_rfl, by norm_num⟩
private def idle : Round := ⟨0, 0, le_rfl, le_rfl, by norm_num⟩
private def noise : Round := ⟨0, 1/2, le_rfl, by norm_num, by norm_num⟩

private lemma up_play (n : ℕ) (f : Payoff) (z : ℤ) :
    play (List.replicate n up) f z = f (z+n) := by
  induction n generalizing z with
  | zero => simp [play]
  | succ n ih =>
    rw [List.replicate_succ, play, step, ih]
    simp [up, show z + 1 + ↑n = z + ↑(n+1) by omega]

private lemma spread_refl (rs : List Round) : List.Forall₂ Spread rs rs := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons ⟨rfl, le_rfl⟩ ih

/-- Deterministic upward steps suffice to recover the curvature at each point. -/
theorem concave_of_noise_decreases {f : Payoff} (hm : NoiseDecreases f) :
    ConcaveRight f := by
  intro z hz
  let rs := List.replicate z.toNat up
  have h := hm (idle :: rs) (noise :: rs)
    (.cons ⟨rfl, by norm_num [idle, noise]⟩ (spread_refl rs))
  have h' := sub_nonneg.mpr h
  rw [spread_identity idle noise rs f rfl] at h'
  simp only [rs, up_play, zero_add, Int.toNat_of_nonneg hz, noise, idle] at h'
  linarith

theorem noise_decreases_iff {f : Payoff} (ho : Function.Odd f) :
    NoiseDecreases f ↔ ConcaveRight f :=
  ⟨concave_of_noise_decreases, noise_decreases_of_concave ho⟩

/-- A pair of independent coins with the first weakly favored. -/
structure Coins where
  p : ℝ
  q : ℝ
  hq : 0 ≤ q
  hqp : q ≤ p
  hp : p ≤ 1

def Coins.gap (x : Coins) : ℝ := x.p - x.q

def Coins.round (x : Coins) : Round where
  d := x.gap
  b := (1-x.p) * x.q
  hd := sub_nonneg.mpr x.hqp
  hb := mul_nonneg (sub_nonneg.mpr x.hp) x.hq
  hc := by
    have hu := mul_nonneg (x.hq.trans x.hqp) x.hq
    have hv := mul_nonneg (sub_nonneg.mpr x.hp) (sub_nonneg.mpr (x.hqp.trans x.hp))
    unfold Coins.gap
    linarith

/-- Center the two probabilities symmetrically around 1/2. -/
def Coins.center (x : Coins) : Coins where
  p := (1+x.gap)/2
  q := (1-x.gap)/2
  hq := by unfold Coins.gap; linarith [x.hp, x.hq]
  hqp := by unfold Coins.gap; linarith [x.hqp]
  hp := by unfold Coins.gap; linarith [x.hp, x.hq]

/-- Give the weaker player a deterministic zero. -/
def Coins.edge (x : Coins) : Coins where
  p := x.gap
  q := 0
  hq := le_rfl
  hqp := sub_nonneg.mpr x.hqp
  hp := by unfold Coins.gap; linarith [x.hp, x.hq]

theorem edge_spread (x : Coins) : Spread x.edge.round x.round := by
  constructor
  · simp [Coins.round, Coins.edge, Coins.gap]
  · simpa [Coins.round, Coins.edge] using x.round.hb

theorem center_spread (x : Coins) : Spread x.round x.center.round := by
  constructor
  · simp only [Coins.round, Coins.center, Coins.gap]
    ring_nf
  · simp only [Coins.round, Coins.center, Coins.gap]
    nlinarith [sq_nonneg (1 - x.p - x.q)]

def score (z : ℤ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

def margin (xs : List Coins) : ℝ := play (xs.map Coins.round) score 0

theorem score_odd : Function.Odd score := by
  intro z
  unfold score
  split_ifs <;> norm_num <;> omega

theorem score_concave : ConcaveRight score := by
  intro z hz
  unfold curvature score
  split_ifs <;> norm_num <;> omega

/-- Simultaneously center every pair to attain the smallest possible margin,
or move each pair to the edge to attain the largest, preserving every gap. -/
theorem sharp_extremizers (xs : List Coins) :
    margin (xs.map Coins.center) ≤ margin xs ∧ margin xs ≤ margin (xs.map Coins.edge) := by
  have hf := noise_decreases_of_concave score_odd score_concave
  constructor
  · apply hf
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (center_spread x) ih
  · apply hf
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (edge_spread x) ih

private theorem edge_pos (xs : List Coins) (z : ℤ) (hz : 0 < z) :
    play ((xs.map Coins.edge).map Coins.round) score z = 1 := by
  induction xs generalizing z with
  | nil => simp [play, score, hz]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, play, step, ih (z+1) (by omega), ih z hz]
    simp [Coins.edge, Coins.round]

theorem edge_formula (xs : List Coins) :
    margin (xs.map Coins.edge) = 1 - (xs.map fun x => 1 - x.gap).prod := by
  induction xs with
  | nil => simp [margin, play, score]
  | cons x xs ih =>
    unfold margin at ih ⊢
    rw [List.map_cons, List.map_cons, play, step, edge_pos xs (0+1) (by omega), ih,
      List.map_cons, List.prod_cons]
    simp [Coins.edge, Coins.round, Coins.gap]
    ring_nf

end CoinRace

#print axioms CoinRace.noise_decreases_iff
#print axioms CoinRace.sharp_extremizers
#print axioms CoinRace.edge_formula
