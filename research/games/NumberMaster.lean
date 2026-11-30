import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Y. Yang's Number Master, single-draw rule (MathOverflow 449250).
The initial capital is one. A failed path has zero payoff. -/
namespace NumberMaster
open Finset
open scoped ENNReal NNReal
noncomputable section

/-- Probability of total increment s on surviving paths. Condition on the last draw. -/
def live (p : PMF ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, s => if s = 0 then 1 else 0
  | n+1, s => ∑' x, if x ≤ s ∧ x ≤ 1 + (s-x) then p x * live p n (s-x) else 0

/-- Law of the unrestricted sum of n independent draws. -/
def total (p : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | n+1 => p.bind fun x => (total p n).map (· + x)

private theorem total_succ (p : PMF ℕ) (n b : ℕ) :
    total p (n+1) b = ∑' x, if x ≤ b then p x * total p n (b-x) else 0 := by
  rw [total, PMF.bind_apply]
  apply tsum_congr
  intro x
  rw [PMF.map_apply]
  by_cases hx : x ≤ b
  · rw [if_pos hx, tsum_eq_single (b-x)]
    · simp [Nat.sub_add_cancel hx]
    · intro y hy
      exact if_neg (by omega)
  · simp [hx, show ∀ y : ℕ, b ≠ y + x by intro y; omega]

/-- Sum of the masses of all splits into independent blocks with totals a and b. -/
private def cuts (p : PMF ℕ) (n a b : ℕ) :=
  ∑ k ∈ range (n+1), total p k a * total p (n-k) b

private theorem cuts_symm (p : PMF ℕ) (n a b : ℕ) : cuts p n a b = cuts p n b a := by
  unfold cuts
  rw [← sum_range_reflect (fun k => total p k b * total p (n-k) a)]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  simp only [Nat.add_sub_cancel, show n - (n-k) = k by omega, mul_comm]

private theorem extend_cut (p : PMF ℕ) (n a b : ℕ) :
    (∑' x, if x ≤ b then p x * cuts p n a (b-x) else 0) ≤ cuts p (n+1) a b := by
  classical
  calc
    _ = ∑' x, ∑ k ∈ range (n+1), total p k a *
        (if x ≤ b then p x * total p (n-k) (b-x) else 0) := by
      apply tsum_congr
      intro x
      by_cases h : x ≤ b <;> simp [h, cuts, mul_sum, mul_left_comm]
    _ = ∑ k ∈ range (n+1), total p k a * total p (n+1-k) b := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [ENNReal.tsum_mul_left, ← total_succ, show n+1-k = n-k+1 by omega]
    _ ≤ _ := by
      unfold cuts
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => zero_le)

/-- On each fixed total, every possible split bounds the surviving probability.
Reflect the split so the larger portion can accommodate any legal last draw. -/
theorem live_le_cuts (p : PMF ℕ) (n a b : ℕ) : live p n (a+b) ≤ cuts p n a b := by
  induction n generalizing a b with
  | zero =>
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, live, cuts, total, PMF.pure_apply]
  | succ n ih =>
    suffices h : ∀ i j : ℕ, i ≤ j → live p (n+1) (i+j) ≤ cuts p (n+1) i j by
      rcases le_total a b with hab | hba
      · exact h a b hab
      · rw [cuts_symm, Nat.add_comm a b]; exact h b a hba
    intro i j hij
    apply le_trans _ (extend_cut p n i j)
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ≤ i+j ∧ x ≤ 1+(i+j-x)
    · have hxj : x ≤ j := by omega
      rw [if_pos hx, if_pos hxj, show i+j-x = i+(j-x) by omega]
      exact mul_le_mul_right (ih i (j-x)) _
    · simp [hx]

private theorem diagonal_mass (f : ℕ → ℝ≥0∞) :
    (∑' s : ℕ, (s+1 : ℕ) * f s) = ∑' a : ℕ, ∑' b : ℕ, f (a+b) := by
  rw [← ENNReal.tsum_prod, ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun z : ℕ × ℕ => f (z.1 + z.2)), ENNReal.tsum_sigma']
  apply tsum_congr
  intro s
  rw [tsum_fintype]
  simp only [HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  have h (z : antidiagonal s) : z.val.1 + z.val.2 = s := mem_antidiagonal.mp z.property
  simp [h, nsmul_eq_mul]

/-- At every horizon the expected terminal score of the single-draw game is at most n+1. -/
theorem expected_score_le (p : PMF ℕ) (n : ℕ) :
    (∑' s : ℕ, (s+1 : ℕ) * live p n s) ≤ n+1 := by
  rw [diagonal_mass]
  calc
    _ ≤ ∑' a : ℕ, ∑' b : ℕ, cuts p n a b :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => live_le_cuts p n a b
    _ = _ := by
      simp only [cuts, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
        ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]

private theorem live_step (p : PMF ℕ) (n : ℕ) (F : ℕ → ℝ≥0∞) :
    (∑' s, live p (n+1) s * F s) =
    ∑' t, live p n t * ∑' x, if x ≤ 1+t then p x * F (t+x) else 0 := by
  simp only [live, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  conv_rhs => rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  let f := fun s : ℕ => (if x ≤ s ∧ x ≤ 1+(s-x) then p x * live p n (s-x) else 0) * F s
  change (∑' s, f s) = _
  calc
    _ = (∑ s ∈ range x, f s) + ∑' t, f (t+x) := (Summable.sum_add_tsum_nat_add' (f := f) (k := x) ENNReal.summable).symm
    _ = _ := by
      dsimp only [f]
      have hz : ∑ s ∈ range x,
          (if x ≤ s ∧ x ≤ 1+(s-x) then p x * live p n (s-x) else 0) * F s = 0 := by
        apply sum_eq_zero
        intro s hs
        have := mem_range.mp hs
        simp [show ¬ x ≤ s by omega]
      rw [hz, zero_add]
      apply tsum_congr
      intro t
      simp only [Nat.le_add_left, Nat.add_sub_cancel, true_and]
      split_ifs <;> simp [mul_left_comm, mul_assoc]

open MeasureTheory
/-- Integrate the successive independent draws. s is the sum of accepted
increments, so the next draw must be at most 1+s. A loss pays zero. -/
def payoff (μ : Measure ℝ≥0) : ℕ → (ℝ≥0 → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F 0
  | n+1, F => payoff μ n (fun s => ∫⁻ x, if x ≤ 1+s then F (s+x) else 0 ∂μ)

def score (μ : Measure ℝ≥0) (n : ℕ) := payoff μ n (fun s => 1 + (s : ℝ≥0∞))

private def rounded (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : PMF ℕ :=
  letI := Measure.isProbabilityMeasure_map (μ := μ) (Nat.measurable_ceil.aemeasurable)
  (μ.map Nat.ceil).toPMF

private theorem rounded_integral (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (g : ℕ → ℝ≥0∞) :
    (∫⁻ x, g ⌈x⌉₊ ∂μ) = ∑' j, rounded μ j * g j := by
  rw [← lintegral_map (measurable_of_countable g) Nat.measurable_ceil, lintegral_countable']
  exact tsum_congr fun _ => mul_comm ..

private theorem compare_rounded (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ)
    (F : ℝ≥0 → ℝ≥0∞) (G : ℕ → ℝ≥0∞) (h : ∀ (s : ℝ≥0) (t : ℕ), s ≤ (t : ℝ≥0) → F s ≤ G t) :
    payoff μ n F ≤ ∑' t, live (rounded μ) n t * G t := by
  induction n generalizing F G with
  | zero =>
    simpa [payoff, live, ite_mul] using h 0 0 (by simp)
  | succ n ih =>
    rw [payoff, live_step]
    apply ih
    intro s t hst
    calc
      _ ≤ ∫⁻ x, (fun j : ℕ => if j ≤ 1+t then G (t+j) else 0) ⌈x⌉₊ ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ≤ 1+s
        · have hj : ⌈x⌉₊ ≤ 1+t := Nat.ceil_le.mpr (by push_cast; exact hx.trans (add_le_add_right hst 1))
          simp only [if_pos hx, if_pos hj]
          apply h
          push_cast
          exact add_le_add hst (Nat.le_ceil _)
        · simp [hx]
      _ = _ := by
        rw [rounded_integral μ (fun j : ℕ => if j ≤ 1+t then G (t+j) else 0)]
        apply tsum_congr
        intro j
        split_ifs <;> simp

/-- Yang's proposed upper bound for every Borel law on nonnegative real draws. -/
theorem score_le (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ) : score μ n ≤ n+1 := by
  apply le_trans (compare_rounded μ n _ (fun t => (t+1 : ℕ)) ?_)
  · simpa only [mul_comm] using expected_score_le (rounded μ) n
  · intro s t h
    push_cast
    rw [add_comm (t : ℝ≥0∞)]
    gcongr
    exact_mod_cast h

private theorem payoff_ones (n : ℕ) (F : ℝ≥0 → ℝ≥0∞) :
    payoff (Measure.dirac 1) n F = F n := by
  induction n generalizing F with
  | zero => simp [payoff]
  | succ n ih =>
    rw [payoff, ih, lintegral_dirac]
    simp

theorem score_ones (n : ℕ) : score (Measure.dirac 1) n = n+1 := by
  simp [score, payoff_ones, add_comm]

private theorem natural_score_le_mass (p : PMF ℕ) (n : ℕ) :
    (∑' s : ℕ, (s+1 : ℕ) * live p n s) ≤ n + ∑' s, live p n s := by
  rw [diagonal_mass, tsum_eq_zero_add' ENNReal.summable, add_comm (n : ℝ≥0∞)]
  simp only [zero_add]
  apply add_le_add_right
  calc
    _ ≤ ∑' a : ℕ, ∑' b : ℕ, cuts p n (a+1) b :=
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => live_le_cuts ..
    _ = ∑ k ∈ range n, ∑' a : ℕ, total p (k+1) (a+1) := by
      simp only [cuts, sum_range_succ' (fun k => total p k _ * total p (n-k) _) n,
        total, PMF.pure_apply, Nat.succ_ne_zero, if_false, zero_mul, add_zero,
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ENNReal.tsum_mul_left,
        PMF.tsum_coe, mul_one]
    _ ≤ ∑ _k ∈ range n, (1 : ℝ≥0∞) := by
      apply sum_le_sum
      intro k _
      have h := (total p (k+1)).tsum_coe
      rw [tsum_eq_zero_add' ENNReal.summable] at h
      exact h ▸ le_add_left (le_refl _)
    _ = _ := by simp

private theorem mass_step_le (p : PMF ℕ) (n : ℕ) :
    (∑' t, live p (n+1) t) ≤ ∑' t, live p n t := by
  have step := live_step p n (fun _ => 1)
  simp only [mul_one] at step
  rw [step]
  apply ENNReal.tsum_le_tsum
  intro t
  calc
    _ ≤ live p n t * ∑' x, p x := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro x
      split_ifs <;> simp
    _ = _ := by rw [p.tsum_coe, mul_one]

private theorem mass_first (p : PMF ℕ) (n : ℕ) :
    (∑' t, live p (n+1) t) ≤ ∑' x, if x ≤ 1 then p x else 0 := by
  induction n with
  | zero =>
    have h := live_step p 0 (fun _ => 1)
    simpa [live, ite_mul] using h.le
  | succ n ih => exact (mass_step_le p _).trans ih

/-- Any positive probability of losing the first draw creates a strict deficit. -/
private theorem score_le_first (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ) :
    score μ (n+1) ≤ (n+1 : ℕ) + μ (Set.Iic 1) := by
  have h := compare_rounded μ (n+1) (fun s => 1+(s : ℝ≥0∞)) (fun t => (t+1 : ℕ))
    (by intro s t h; push_cast; rw [add_comm (t : ℝ≥0∞)]; gcongr; exact_mod_cast h)
  have h' := (natural_score_le_mass (rounded μ) (n+1)).trans (add_le_add_right (mass_first _ n) _)
  apply (le_trans h (by simpa only [mul_comm] using h')).trans_eq
  congr 1
  have eqn := rounded_integral μ (fun j => if j ≤ 1 then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at eqn
  rw [← eqn]
  have eqf : (fun x : ℝ≥0 => if ⌈x⌉₊ ≤ 1 then (1 : ℝ≥0∞) else 0) =
      (Set.Iic (1 : ℝ≥0)).indicator 1 := by ext x; simp [Set.indicator, Nat.ceil_le]
  rw [eqf, lintegral_indicator_one measurableSet_Iic]

private theorem affine_payoff (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≤ 1) (n : ℕ) (c : ℝ≥0∞) :
    payoff μ n (fun s => c+(s : ℝ≥0∞)) = c + n * ∫⁻ x, (x : ℝ≥0∞) ∂μ := by
  induction n generalizing c with
  | zero => simp [payoff]
  | succ n ih =>
    rw [payoff]
    have he (s : ℝ≥0) : (∫⁻ x, if x ≤ 1+s then c+((s+x : ℝ≥0) : ℝ≥0∞) else 0 ∂μ) =
        (c+(∫⁻ x, (x : ℝ≥0∞) ∂μ)) + s := by
      calc
        _ = ∫⁻ x, (c+(s : ℝ≥0∞))+(x : ℝ≥0∞) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hμ] with x hx
          rw [if_pos (hx.trans (by simp)), ENNReal.coe_add, add_assoc]
        _ = _ := by rw [lintegral_add_left measurable_const]; simp; ac_rfl
    simp_rw [he]
    rw [ih, Nat.cast_succ, add_mul, one_mul]
    ac_rfl

/-- At positive horizons a maximizing Borel law is concentrated at one. -/
theorem score_eq_iff (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ) :
    score μ (n+1) = (n+1 : ℕ) + 1 ↔ μ = Measure.dirac 1 := by
  constructor
  · intro best
    have hfirst := score_le_first μ n
    rw [best] at hfirst
    have hone : μ (Set.Iic 1) = 1 := le_antisymm (prob_le_one) (by
      exact (ENNReal.add_le_add_iff_left (by simp)).mp hfirst)
    have hμ : ∀ᵐ x ∂μ, x ≤ 1 := by
      exact (mem_ae_iff_prob_eq_one measurableSet_Iic).2 hone
    let m := ∫⁻ x, (x : ℝ≥0∞) ∂μ
    have hm : m ≤ 1 := by
      have h := lintegral_mono_ae (μ := μ) (f := fun x : ℝ≥0 => (x : ℝ≥0∞))
        (g := fun _ => 1) (by filter_upwards [hμ] with x hx; exact_mod_cast hx)
      simpa [m] using h
    have hmean : m = 1 := by
      apply le_antisymm hm
      by_contra! lt
      have strict : (↑(n+1 : ℕ) : ℝ≥0∞) * m < (↑(n+1 : ℕ) : ℝ≥0∞) * 1 :=
        ENNReal.mul_lt_mul_right (by simp) (by simp) lt
      have loss := ENNReal.add_lt_add_left (a := 1) (by simp) strict
      rw [score, affine_payoff μ hμ] at best
      simp only [mul_one] at loss
      change 1 + (↑(n+1 : ℕ) : ℝ≥0∞) * m = _ at best
      rw [best, add_comm] at loss
      exact lt_irrefl _ loss
    have he : (fun x : ℝ≥0 => (x : ℝ≥0∞)) =ᵐ[μ] fun _ => 1 := by
      apply ae_eq_of_ae_le_of_lintegral_le
      · filter_upwards [hμ] with x hx; exact_mod_cast hx
      · change m ≠ ⊤; simp [hmean]
      · exact measurable_const.aemeasurable
      · rw [lintegral_const]; simpa using hmean.ge
    have hx : (id : ℝ≥0 → ℝ≥0) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [he] with x hx
      exact_mod_cast hx
    calc
      μ = μ.map id := Measure.map_id.symm
      _ = μ.map (fun _ => 1) := Measure.map_congr hx
      _ = _ := by simp [Measure.map_const]
  · rintro rfl; exact score_ones _

/-- On a sampled road, the last number must be affordable after all previous
numbers have been accepted. -/
def survives : (n : ℕ) → (Fin n → ℝ≥0) → Prop
  | 0, _ => True
  | n+1, w => survives n (Fin.init w) ∧ w (Fin.last n) ≤ 1 + ∑ i, Fin.init w i

private theorem measurable_survives (n : ℕ) : MeasurableSet {w | survives n w} := by
  induction n with
  | zero => simp [survives]
  | succ n ih =>
    apply MeasurableSet.inter
    · exact (show Measurable (Fin.init : (Fin (n+1) → ℝ≥0) → Fin n → ℝ≥0) from
        measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc) ih
    · apply measurableSet_le (measurable_pi_apply _)
      apply measurable_const.add
      apply Finset.measurable_fun_sum
      exact fun i _ => measurable_pi_apply i.castSucc

open Classical in
def roadPay (n : ℕ) (F : ℝ≥0 → ℝ≥0∞) (w : Fin n → ℝ≥0) :=
  if survives n w then F (∑ i, w i) else 0

private theorem measurable_roadPay (n : ℕ) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    Measurable (roadPay n F) :=
  Measurable.ite (measurable_survives _) (hF.comp (by fun_prop)) measurable_const

private theorem roadPay_integral (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, roadPay n F w ∂Measure.pi (fun _ => μ)) = payoff μ n F := by
  classical
  induction n generalizing F with
  | zero => simp [roadPay, survives, payoff]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ≥0) (Fin.last n)).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm
    have step (x : ℝ≥0) (w : Fin n → ℝ≥0) :
        roadPay (n+1) F (e (x,w)) = roadPay n (fun s => if x ≤ 1+s then F (s+x) else 0) w := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last',
        roadPay, survives, Fin.sum_univ_castSucc, Fin.init_snoc, ite_and]
    rw [← he.lintegral_comp_emb e.measurableEmbedding, payoff]
    change (∫⁻ z, roadPay (n+1) F (e z) ∂μ.prod (Measure.pi (fun _ : Fin n => μ))) = _
    rw [lintegral_prod_symm' (fun z => roadPay (n+1) F (e z)) ((measurable_roadPay _ hF).comp e.measurable)]
    simp_rw [step]
    let G := fun s : ℝ≥0 => ∫⁻ x, if x ≤ 1+s then F (s+x) else 0 ∂μ
    have hG : Measurable G := by
      apply Measurable.lintegral_prod_right' (ν := μ) (f := fun z : ℝ≥0 × ℝ≥0 => if z.2 ≤ 1+z.1 then F (z.1+z.2) else 0)
      exact Measurable.ite (measurableSet_le measurable_snd (measurable_const.add measurable_fst))
        (hF.comp (measurable_fst.add measurable_snd)) measurable_const
    rw [← ih hG]
    apply lintegral_congr
    intro w
    by_cases h : survives n w <;> simp [roadPay, h, G]

/-- The original game, integrated on the finite product of the common road
law. At each positive horizon the point mass at one is the unique optimizer. -/
theorem question_one (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (n : ℕ) :
    let value := ∫⁻ w, roadPay (n+1) (fun s => 1+(s : ℝ≥0∞)) w ∂Measure.pi (fun _ => μ)
    value ≤ (n+1 : ℕ) + 1 ∧ (value = (n+1 : ℕ) + 1 ↔ μ = Measure.dirac 1) := by
  dsimp only
  rw [roadPay_integral μ _ (by fun_prop)]
  exact ⟨score_le μ _, score_eq_iff μ _⟩

#print axioms question_one
end
end NumberMaster
