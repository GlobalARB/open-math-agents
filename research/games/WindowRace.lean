import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A first-hit comparison for finite-range dependent races

Each start time has two mutually exclusive labels of equal marginal probability.
Under separation of disjoint blocks and stationarity of two-window probabilities,
a single inequality involving only lags 1 through m+1 guarantees a strict
advantage at every start time after the first. No assumption of independent
overlapping windows or positive probability of an infinite avoidance event.
-/

open MeasureTheory Finset
namespace WindowRace
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Time is the zero-based start of a window. -/
abbrev Events (Ω : Type*) := Bool → ℕ → Set Ω

def hit (E : Events Ω) (i : ℕ) := E false i ∪ E true i
def avoid (E : Events Ω) (t : ℕ) := {ω | ∀ i < t, ω ∉ hit E i}
def survive (μ : Measure Ω) (E : Events Ω) (t : ℕ) := μ.real (avoid E t)
def first (μ : Measure Ω) (E : Events Ω) (b : Bool) (n : ℕ) :=
  μ.real (avoid E n ∩ E b n)
def overlap (μ : Measure Ω) (E : Events Ω) (b : Bool) (d : ℕ) :=
  μ.real (hit E 0 ∩ E b d)

/-- A label at i may depend on observations i through i+m. We only use
the independence of the indicated one- and two-window tests from the
avoidance event on observations strictly before i. -/
structure Law (μ : Measure Ω) (E : Events Ω) (m : ℕ) (p : ℝ) : Prop where
  measurable : ∀ b i, MeasurableSet (E b i)
  exclusive : ∀ i, Disjoint (E false i) (E true i)
  single : ∀ b i, μ.real (avoid E (i-m) ∩ E b i) = survive μ E (i-m) * p
  pair : ∀ b i d, 0 < d → d ≤ m+1 →
    μ.real (avoid E (i-m) ∩ (hit E i ∩ E b (i+d))) =
      survive μ E (i-m) * overlap μ E b d

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Events Ω} {m : ℕ} {p : ℝ}

omit [MeasurableSpace Ω] in
private lemma earlier {i j : ℕ} (h : i ≤ j) : avoid E j ⊆ avoid E i :=
  fun _ hx t ht => hx t (ht.trans_le h)

private lemma decreasing (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Events Ω)
    {i j : ℕ} (h : i ≤ j) : survive μ E j ≤ survive μ E i :=
  measureReal_mono (earlier h)

omit [IsProbabilityMeasure μ] in
private lemma measurable_avoid (H : Law μ E m p) (n : ℕ) : MeasurableSet (avoid E n) := by
  have eq : avoid E n = ⋂ i ∈ range n, (hit E i)ᶜ := by
    ext x
    simp [avoid]
  rw [eq]
  exact MeasurableSet.biInter (Set.to_countable _)
    (fun i _ => ((H.measurable false i).union (H.measurable true i)).compl)

private lemma prob_empty (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Events Ω) :
    survive μ E 0 = 1 := by simp [survive,avoid]

lemma Law.marginal (H : Law μ E m p) (b : Bool) : μ.real (E b 0) = p := by
  have a := H.single b 0
  simpa [survive, avoid] using a

private lemma increment (H : Law μ E m p) (n : ℕ) :
    survive μ E n - survive μ E (n+1) ≤ survive μ E (n-m) * (2*p) := by
  have h : avoid E n ⊆ avoid E (n+1) ∪
      ((avoid E (n-m) ∩ E false n) ∪ (avoid E (n-m) ∩ E true n)) := by
    intro x hx
    by_cases he : x ∈ hit E n
    · right
      have h0 : x ∈ avoid E (n-m) := earlier (Nat.sub_le ..) hx
      rcases he with he|he
      · exact Or.inl ⟨h0,he⟩
      · exact Or.inr ⟨h0,he⟩
    · left
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact hx _ hi
      · exact he
  have h1 := (measureReal_mono (μ:=μ) h).trans (measureReal_union_le _ _)
  have h2 := h1.trans (add_le_add le_rfl (measureReal_union_le _ _))
  rw [H.single, H.single] at h2
  unfold survive at *
  linarith

/-- Compare avoidance probabilities up to m starts apart. -/
theorem Law.survival_ratio (H : Law μ E m p) {b : ℝ} (hb : 0<b)
    (small : m*(2*p) ≤ b*(1-b)) (n : ℕ) :
    b * survive μ E (n-m) ≤ survive μ E n := by
  have hp : 0 ≤ p := by rw [← H.marginal false]; exact measureReal_nonneg
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let t := n-m
    let F := survive μ E
    have bound (i : ℕ) (hi : t ≤ i) (hi' : i < n) :
        b * (F i - F (i+1)) ≤ F t * (2*p) := by
      apply (mul_le_mul_of_nonneg_left (increment H i) hb.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((ih i hi').trans (decreasing μ E hi)) (by positivity)
    have hf : 0 ≤ F t := measureReal_nonneg
    have total (j : ℕ) (hj : t ≤ j) (hj' : j ≤ n) :
        b * (F t - F j) ≤ (↑(j-t):ℝ) * (F t * (2*p)) := by
      induction j with
      | zero => simp [show t=0 by omega]
      | succ j prev =>
        by_cases he : t = j+1
        · simp [he]
        have hh := prev (by omega) (by omega)
        have hi := bound j (by omega) (by omega)
        rw [show j+1-t=(j-t)+1 by omega, Nat.cast_add,Nat.cast_one]
        linarith
    have ht := total n (Nat.sub_le ..) le_rfl
    have hm : (↑(n-t):ℝ) ≤ m := by exact_mod_cast (show n-t ≤ m by unfold t; omega)
    have hn := ht.trans (mul_le_mul_of_nonneg_right hm (by positivity))
    have hlast := mul_le_mul_of_nonneg_left small hf
    change b * F t ≤ F n
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith

theorem Law.survival_positive (H : Law μ E m p) (hm : 0<m)
    {b : ℝ} (hb : 0<b) (small : m*(2*p) ≤ b*(1-b)) (n : ℕ) :
    0 < survive μ E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [prob_empty]; norm_num
    exact lt_of_lt_of_le (mul_pos hb (ih (n-m) (by omega))) (H.survival_ratio hb small n)


/-- A final occurrence preceded by some hit in the conflicting starts,
and by no hit before those. -/
private def excluded (E : Events Ω) (m : ℕ) (b : Bool) (n : ℕ) :=
  (avoid E (n-m) ∩ E b n) \ (avoid E n ∩ E b n)

private lemma split_mass (H : Law μ E m p) (b : Bool) (n : ℕ) :
    μ.real (excluded E m b n) = survive μ E (n-m)*p - first μ E b n := by
  unfold excluded first
  rw [measureReal_sdiff (show avoid E n ∩ E b n ⊆ avoid E (n-m) ∩ E b n from
      Set.inter_subset_inter (earlier (Nat.sub_le ..)) (Set.Subset.refl _))
      ((measurable_avoid H n).inter (H.measurable b n)), H.single]

private def test (E : Events Ω) (m : ℕ) (b : Bool) (i d : ℕ) :=
  avoid E (i-m) ∩ (hit E i ∩ E b (i+d))

omit [IsProbabilityMeasure μ] in
private lemma test_prob (H : Law μ E m p) (b : Bool) (i : ℕ)
    {d : ℕ} (hd : 0<d) (hd' : d ≤ m+1) :
    μ.real (test E m b i d) = survive μ E (i-m)*overlap μ E b d :=
  H.pair b i d hd hd'

private lemma overlap_nn (μ : Measure Ω) (E : Events Ω) (b : Bool) (d : ℕ) :
    0 ≤ overlap μ E b d := measureReal_nonneg

/-- A one-step overlap gives the main term. The loss occurs at the single
start just outside the conflicting range, m+1 earlier than the final start. -/
private lemma main_lower (H : Law μ E m p) (hm : 0<m) (b : Bool) (n : ℕ) :
    survive μ E (n-m)*overlap μ E b 1 ≤ μ.real (excluded E m b (n+1)) +
      survive μ E (n-m-m)*overlap μ E b (m+1) := by
  rw [← test_prob H b n (by decide : 0<1) (by omega),
    ← test_prob H b (n-m) (by omega : 0<m+1) le_rfl]
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro x ⟨ha,hb,hc⟩
  by_cases hh : x ∈ avoid E (n+1-m)
  · exact Or.inl ⟨⟨hh,hc⟩,fun h => h.1 n (by omega) hb⟩
  · right
    have he : m ≤ n := by
      by_contra h
      apply hh
      intro i hi
      omega
    have hh' : x ∈ hit E (n-m) := by
      by_contra h
      apply hh
      intro i hi
      by_cases h' : i=n-m
      · rwa [h']
      · exact ha i (by omega)
    exact ⟨earlier (Nat.sub_le ..) ha,hh',by rwa [show n-m+(m+1)=n+1 by omega]⟩

/-- Sum the two-window tests over earlier starts. A test with d>n+1
is unused in the covering and only enlarges the bound. -/
private lemma main_upper (H : Law μ E m p) (b : Bool) (n : ℕ) :
    μ.real (excluded E m b (n+1)) ≤ survive μ E (n-m)*overlap μ E b 1 +
      survive μ E (n-m-m) * (∑ d ∈ Icc 2 m, overlap μ E b d) := by
  let Y := fun d => test E m b (n+1-d) d
  have h : excluded E m b (n+1) ⊆ test E m b n 1 ∪ ⋃ d ∈ Icc 2 m, Y d := by
    rintro x ⟨⟨ha,hb⟩,hc⟩
    have hx : ∃ i < n+1, x ∈ hit E i := by
      by_contra! he
      exact hc ⟨he,hb⟩
    obtain ⟨i,hi,hx⟩ := hx
    have he : n+1-m ≤ i := le_of_not_gt (fun hu => ha i hu hx)
    by_cases h' : i=n
    · subst i
      exact Or.inl ⟨earlier (by omega) ha,hx,hb⟩
    · right
      apply Set.mem_biUnion (mem_Icc.mpr (show 2 ≤ n+1-i ∧ n+1-i ≤ m by omega))
      unfold Y test
      rw [show n+1-(n+1-i)=i by omega, show i+(n+1-i)=n+1 by omega]
      exact ⟨earlier (by omega) ha,hx,hb⟩
  have hu := (measureReal_mono (μ:=μ) h).trans (measureReal_union_le _ _)
  rw [test_prob H b n (by decide : 0<1) (by omega)] at hu
  apply hu.trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  unfold Y
  rw [test_prob H b (n+1-d) (by omega : 0<d) (by omega)]
  exact mul_le_mul_of_nonneg_right (decreasing μ E (by omega)) (overlap_nn ..)


/-- Error in the signed comparison for one choice of the favored label. -/
def remainder (μ : Measure Ω) (E : Events Ω) (m : ℕ) (b : Bool) :=
  overlap μ E (!b) (m+1) + ∑ d ∈ Icc 2 m, overlap μ E b d

/-- The two-window data control each difference of first-hit probabilities.
Exchanging the label also supplies the other side of the estimate. -/
theorem Law.first_bound (H : Law μ E m p) (hm : 0<m) (b : Bool) (n : ℕ) :
    survive μ E (n-m) * (overlap μ E (!b) 1 - overlap μ E b 1) -
      survive μ E (n-m-m) * remainder μ E m b ≤
        first μ E b (n+1) - first μ E (!b) (n+1) := by
  have ha := main_lower H hm (!b) n
  have hb := main_upper H b n
  rw [split_mass H] at ha hb
  unfold remainder
  linarith

/-- A strictly local test for strict dominance at *every* stopping length
after the first. The criterion uses at most 2m+2 consecutive observations
in an iid sliding-window model of width m+1. -/
theorem Law.wins_at_every_length (H : Law μ E m p) (hm : 0<m)
    {r : ℝ} (hr : 0<r) (small : m*(2*p) ≤ r*(1-r)) (b : Bool)
    (edge : remainder μ E m b < r * (overlap μ E (!b) 1 - overlap μ E b 1))
    {t : ℕ} (ht : 0<t) : first μ E (!b) t < first μ E b t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have nonneg : 0≤remainder μ E m b := add_nonneg (overlap_nn ..)
    (sum_nonneg fun _ _ => overlap_nn ..)
  have positive := pos_of_mul_pos_right (nonneg.trans_lt edge) hr.le
  have cmp := mul_le_mul_of_nonneg_right (H.survival_ratio hr small (n-m)) positive.le
  have strict := mul_lt_mul_of_pos_left edge (H.survival_positive hm hr small (n-m-m))
  apply sub_pos.mp
  apply lt_of_lt_of_le _ (H.first_bound hm b n)
  linarith

#print axioms Law.first_bound
#print axioms Law.wins_at_every_length


/-- A uniform geometric tail, including the disjoint start m+1. -/
private lemma geom_tail {x : ℝ} (hx : 0<x) (hx' : x≤1/4) (m : ℕ) (hm : 0<m) :
    3*(∑ d ∈ Icc 2 m, x^d) + 4*x^(m+1) ≤ 4*x^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m
      norm_num [show Icc (2:ℕ) 1 = ∅ by decide]
    rw [sum_Icc_succ_top (by omega : 2 ≤ m+1),pow_succ x (m+1)]
    linarith [ih (by omega),mul_le_mul_of_nonneg_right hx' (pow_nonneg hx.le (m+1))]

private lemma geom_small {x : ℝ} (hx : 0<x) (hx' : x≤1/4) (m : ℕ) :
    m*(2*x^(m+1)) ≤ 3/4*(1-3/4) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases h : m=0
    · subst m
      norm_num
      nlinarith
    rw [Nat.cast_succ, pow_succ x (m+1)]
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1≤m)
    have he : ((m:ℝ)+1)*x ≤ m := by nlinarith
    linarith only [ih,mul_le_mul_of_nonneg_right he (by positivity : 0≤x^(m+1))]

/-- In particular this applies to two words of length m+1 over an iid
uniform alphabet with at least four symbols. A one-count advantage
at lag one suffices, whatever all longer overlaps may be. -/
theorem Law.geometric_wins {x : ℝ} (H : Law μ E m (x^(m+1))) (hm : 0<m)
    (hx : 0<x) (hx' : x ≤ 1/4)
    (bound : ∀ b d, d ≤ m+1 → overlap μ E b d ≤ 2*x^(m+1)*x^d)
    (b : Bool) (edge : x^(m+1)*x ≤ overlap μ E (!b) 1 - overlap μ E b 1)
    {t : ℕ} (ht : 0<t) : first μ E (!b) t < first μ E b t := by
  apply H.wins_at_every_length hm (by norm_num : (0:ℝ)<3/4) (geom_small hx hx' m) b _ ht
  have ht1 : remainder μ E m b ≤
      2*x^(m+1)*(x^(m+1) + ∑ d ∈ Icc 2 m, x^d) := by
    rw [remainder,mul_add,mul_sum]
    exact add_le_add (bound _ _ le_rfl)
      (sum_le_sum fun i hi => bound _ _ ((mem_Icc.mp hi).2.trans (Nat.le_succ _)))
  apply lt_of_le_of_lt ht1
  have ht2 : 3*(x^(m+1) + ∑ d ∈ Icc 2 m, x^d) ≤ x := by
    have h' : 4*x^2 ≤ x := by nlinarith
    linarith only [h', geom_tail hx hx' m hm, pow_nonneg hx.le (m+1)]
  linarith only [edge, mul_le_mul_of_nonneg_left ht2 (pow_nonneg hx.le (m+1)),
    mul_pos (pow_pos hx (m+1)) hx]

#print axioms Law.geometric_wins
end
end WindowRace
