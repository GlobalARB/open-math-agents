import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A potential for Number Master when the player may choose from two iid offers.
The road law is any Borel probability measure on the nonnegative reals. -/
namespace NumberMaster.Paired
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- Each affordable offer adds its value. An unaffordable offer loses. -/
def move (c : ℝ) (x : ℝ≥0) : ℝ := if (x:ℝ) ≤ c then c+x else 0

/-- With two independent draws at each step, use the better outcome.
The zero state stays at zero, including when a new offer is zero. -/
def score (μ : Measure ℝ≥0) : ℕ → ℝ → ℝ≥0∞
  | 0, c => ENNReal.ofReal c
  | n+1, c => ∫⁻ x, ∫⁻ y, score μ n (max (move c x) (move c y)) ∂μ ∂μ

def gain (c : ℝ) (x : ℝ≥0) : ℝ := if (x:ℝ) ≤ c then x/c else 0
def miss (c : ℝ) (x : ℝ≥0) : ℝ := if (x:ℝ) ≤ c then 0 else 1
def capped (c : ℝ) (x : ℝ≥0) : ℝ := min ((x:ℝ)/c) 1
def mass (μ : Measure ℝ≥0) (c : ℝ) : ℝ := ∫ x, capped c x ∂μ

def potential (μ : Measure ℝ≥0) (ε c : ℝ) : ℝ :=
  c * Real.exp (-(18/(ε+mass μ c)))

variable (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]

private theorem gain_bounds {c : ℝ} (hc : 0<c) (x : ℝ≥0) :
    0 ≤ gain c x ∧ gain c x ≤ 1 := by
  unfold gain
  split_ifs with h
  · exact ⟨by positivity, (div_le_one hc).mpr h⟩
  · simp

private theorem miss_bounds (c : ℝ) (x : ℝ≥0) : 0 ≤ miss c x ∧ miss c x ≤ 1 := by
  unfold miss
  split <;> norm_num

private theorem cap_eq {c : ℝ} (hc : 0<c) (x : ℝ≥0) :
    capped c x = gain c x + miss c x := by
  unfold capped gain miss
  split_ifs with h
  · rw [min_eq_left ((div_le_one hc).mpr h),add_zero]
  · rw [min_eq_right ((le_div_iff₀ hc).mpr (by linarith)),zero_add]

private theorem gain_int {c : ℝ} (hc : 0<c) : Integrable (gain c) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (by
    apply Measurable.aestronglyMeasurable
    unfold gain
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop)
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (gain_bounds hc x).1] using
    (gain_bounds hc x).2

private theorem miss_int (c : ℝ) : Integrable (miss c) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (by
    apply Measurable.aestronglyMeasurable
    unfold miss
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop)
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (miss_bounds c x).1] using
    (miss_bounds c x).2

private theorem cap_int {c : ℝ} (hc : 0<c) : Integrable (capped c) μ := by
  rw [show capped c = gain c + miss c from funext (cap_eq hc)]
  exact (gain_int μ hc).add (miss_int μ c)

private theorem mass_eq {c : ℝ} (hc : 0<c) :
    mass μ c = (∫ x, gain c x ∂μ) + ∫ x, miss c x ∂μ := by
  unfold mass
  simp_rw [cap_eq hc]
  exact integral_add (gain_int μ hc) (miss_int μ c)

omit [IsProbabilityMeasure μ] in
private theorem mass_nonneg {c : ℝ} (hc : 0≤c) : 0 ≤ mass μ c :=
  integral_nonneg (fun x => by unfold capped; positivity)

private theorem gain_avg_le {c : ℝ} (hc : 0<c) : (∫ x, gain c x ∂μ) ≤ 1 := by
  simpa using integral_mono (gain_int μ hc) (integrable_const (1:ℝ))
    (show gain c ≤ fun _ => (1:ℝ) from fun x => (gain_bounds hc x).2)

/-- Each affordable offer's contribution shrinks proportionally when capital grows. -/
private theorem mass_drop {c u : ℝ} (hc : 0<c) (hu : 0≤u) (hu' : u≤1) :
    mass μ (c*(1+u)) + (u/2)*(∫ x, gain c x ∂μ) ≤ mass μ c := by
  have hd : 0<c*(1+u) := by positivity
  unfold mass
  rw [← integral_const_mul, ← integral_add (cap_int μ hd) ((gain_int μ hc).const_mul _)]
  apply integral_mono ((cap_int μ hd).add ((gain_int μ hc).const_mul _)) (cap_int μ hc)
  intro x
  change capped _ x + u/2 * gain c x ≤ capped _ x
  unfold capped gain
  split_ifs with h
  · rw [min_eq_left ((div_le_one hc).mpr h)]
    apply le_trans (add_le_add_left (min_le_left _ _) _)
    field_simp
    nlinarith [mul_nonneg (show (0:ℝ) ≤ x by positivity) (mul_nonneg hu (sub_nonneg.mpr hu'))]
  · rw [mul_zero,add_zero,min_eq_right ((le_div_iff₀ hc).mpr (by linarith))]
    exact min_le_right ..

private theorem paid_step {ε c u : ℝ} (he : 0<ε) (hc : 0<c)
    (hr : (ε+mass μ c)^2 ≤ 9*(∫ x, gain c x ∂μ)) (hu : 0≤u) (hu' : u≤1) :
    potential μ ε (c*(1+u)) ≤ potential μ ε c := by
  have drop := mass_drop μ hc hu hu'
  have h0 := mass_nonneg μ hc.le
  have h1 := mass_nonneg μ (by positivity : 0≤c*(1+u))
  have h2 : 0 ≤ ∫ x, gain c x ∂μ := integral_nonneg (fun x => (gain_bounds hc x).1)
  have hle : mass μ (c*(1+u)) ≤ mass μ c := by nlinarith
  have hexp : u + -(18/(ε+mass μ (c*(1+u)))) ≤ -(18/(ε+mass μ c)) := by
    have hmul : u*((ε+mass μ (c*(1+u)))*(ε+mass μ c)) ≤
        u*(9*(∫ x, gain c x ∂μ)) := by
      apply mul_le_mul_of_nonneg_left _ hu
      apply le_trans _ hr
      rw [sq]
      gcongr
    field_simp
    linarith
  unfold potential
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  calc
    _ ≤ Real.exp u * Real.exp _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp u]
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp

omit [IsProbabilityMeasure μ] in
private theorem pot_nonneg (ε : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ potential μ ε c := mul_nonneg hc (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] in
private theorem move_nonneg {c : ℝ} (hc : 0≤c) (x : ℝ≥0) : 0≤move c x := by
  unfold move
  split <;> positivity

private theorem affordable {ε c : ℝ} (he : 0<ε) (hc : 0<c) (x : ℝ≥0) (hx : (x:ℝ)≤c) :
    potential μ ε (move c x) ≤ potential μ ε c * (1+gain c x) ∧
    ((ε+mass μ c)^2 ≤ 9*(∫ y, gain c y ∂μ) → potential μ ε (move c x) ≤ potential μ ε c) := by
  have ⟨hl,hh⟩ := gain_bounds hc x
  have eq : move c x = c*(1+gain c x) := by
    simp only [move,gain,if_pos hx]
    field_simp
  rw [eq]
  refine ⟨?_,fun hr => paid_step μ he hc hr hl hh⟩
  have md := mass_drop μ hc hl hh
  have hr : 0 ≤ ∫ y, gain c y ∂μ := integral_nonneg (fun y => (gain_bounds hc y).1)
  have hle : mass μ (c*(1+gain c x)) ≤ mass μ c := by nlinarith
  have h0 := mass_nonneg μ (by positivity : 0≤c*(1+gain c x))
  unfold potential
  rw [mul_right_comm c (Real.exp _)]
  gcongr

private theorem ordinary_step {ε c : ℝ} (he : 0<ε) (hc : 0<c) (x y : ℝ≥0) :
    potential μ ε (max (move c x) (move c y)) ≤
      potential μ ε c * (1+gain c x+gain c y-miss c x*miss c y) := by
  have h := pot_nonneg μ ε hc.le
  have hx := (gain_bounds hc x).1
  have hy := (gain_bounds hc y).1
  by_cases hX : (x:ℝ)≤c
  · simp only [miss,if_pos hX,zero_mul,sub_zero]
    rcases le_total (move c y) (move c x) with e|e
    · rw [max_eq_left e]
      exact (affordable μ he hc x hX).1.trans (mul_le_mul_of_nonneg_left (by linarith) h)
    · rw [max_eq_right e]
      have hY : (y:ℝ)≤c := by
        by_contra hn
        simp only [move,if_neg hn,if_pos hX] at e
        linarith [x.coe_nonneg]
      exact (affordable μ he hc y hY).1.trans (mul_le_mul_of_nonneg_left (by linarith) h)
  · by_cases hY : (y:ℝ)≤c
    · rw [max_eq_right (by simp only [move,if_neg hX,if_pos hY]; positivity)]
      simpa only [miss,if_pos hY,mul_zero,sub_zero, gain,if_neg hX,add_zero]
        using (affordable μ he hc y hY).1
    · simp [move,miss,gain,hX,hY,potential]

private theorem pair_average {c A : ℝ} (hc : 0<c) (ha : 0≤A)
    (F : ℝ≥0 → ℝ≥0 → ℝ≥0∞)
    (h : ∀ x y, F x y ≤ ENNReal.ofReal (A * (1+gain c x+gain c y-miss c x*miss c y))) :
    (∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ) ≤
      ENNReal.ofReal (A*(1+2*(∫ x, gain c x ∂μ)-(∫ x, miss c x ∂μ)^2)) := by
  let r := ∫ x, gain c x ∂μ
  let t := ∫ x, miss c x ∂μ
  have hi := gain_int μ hc
  have hm := miss_int μ c
  have hr : 0 ≤ r := integral_nonneg fun x => (gain_bounds hc x).1
  have ht : t ≤ 1 := by
    simpa [t] using integral_mono hm (integrable_const (1:ℝ))
      (show miss c ≤ fun _ => (1:ℝ) from fun x => (miss_bounds c x).2)
  have nn (x : ℝ≥0) (u v : ℝ) (hu : 0≤u) (hv : v≤1) :
      0 ≤ A*(1+gain c x+u-miss c x*v) := by
    apply mul_nonneg ha
    have ⟨hx,hx'⟩ := miss_bounds c x
    nlinarith [(gain_bounds hc x).1,mul_le_mul_of_nonneg_left hv hx]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (A*(1+gain c x+r-miss c x*t)) ∂μ := by
      apply lintegral_mono
      intro x
      apply (lintegral_mono (μ:=μ) (h x)).trans
      have had : Integrable (fun y => 1+gain c x+gain c y) μ :=
        (integrable_const _).add hi
      have k : Integrable (fun y => 1+gain c x+gain c y-miss c x*miss c y) μ :=
        had.sub (hm.const_mul _)
      rw [← ofReal_integral_eq_lintegral_ofReal (k.const_mul A)
        (ae_of_all _ fun y => nn x _ _ (gain_bounds hc y).1 (miss_bounds c y).2)]
      rw [integral_const_mul, integral_sub had (hm.const_mul (miss c x)),
        integral_add (integrable_const (1+gain c x)) hi,integral_const_mul]
      simp [r,t]
    _ = _ := by
      have ha1 : Integrable (fun y => 1+gain c y) μ := (integrable_const _).add hi
      have ha2 : Integrable (fun y => 1+gain c y+r) μ := ha1.add (integrable_const _)
      have k : Integrable (fun y => 1+gain c y+r-miss c y*t) μ := ha2.sub (hm.mul_const t)
      rw [← ofReal_integral_eq_lintegral_ofReal (k.const_mul A)
        (ae_of_all _ fun x => nn x r t hr ht)]
      rw [integral_const_mul,integral_sub ha2 (hm.mul_const t),
        integral_add ha1 (integrable_const r),integral_add (integrable_const 1) hi,
        integral_mul_const, integral_const, integral_const,probReal_univ,one_smul,one_smul]
      congr 1
      dsimp [r,t]
      ring

private theorem from_zero (n : ℕ) : score μ n 0 = 0 := by
  have move0 (x : ℝ≥0) : move 0 x = 0 := by
    unfold move
    split_ifs with h
    · linarith [x.coe_nonneg]
    · rfl
  induction n with
  | zero => simp [score]
  | succ n ih => simp [score,move0,ih]

private theorem risk_dominates {ε c : ℝ} (hc : 0<c)
    (hr : ¬(ε+mass μ c)^2 ≤ 9*(∫ x, gain c x ∂μ)) :
    1+2*(∫ x, gain c x ∂μ)-(∫ x, miss c x ∂μ)^2 ≤ Real.exp (ε^2) := by
  rw [mass_eq μ hc] at hr
  let r := ∫ x, gain c x ∂μ
  let t := ∫ x, miss c x ∂μ
  have r0 : 0≤r := integral_nonneg fun x => (gain_bounds hc x).1
  have r1 : r≤1 := gain_avg_le μ hc
  have norm : (ε+(r+t))^2 ≤ 3*(ε^2+r^2+t^2) := by
    nlinarith [sq_nonneg (ε-r), sq_nonneg (r-t), sq_nonneg (ε-t)]
  change ¬ (ε+(r+t))^2 ≤ 9*r at hr
  change 1+2*r-t^2 ≤ _
  nlinarith [Real.add_one_le_exp (ε^2),mul_nonneg r0 (sub_nonneg.mpr r1)]

/-- The same potential works for every horizon and for unbounded Borel laws. -/
theorem score_potential {ε : ℝ} (he : 0<ε) (n : ℕ) (c : ℝ) (hc : 0≤c) :
    score μ n c ≤ ENNReal.ofReal (Real.exp (18/ε+n*ε^2) * potential μ ε c) := by
  induction n generalizing c with
  | zero =>
    simp only [score,Nat.cast_zero,zero_mul,add_zero,potential]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr (by
      have hm := mass_nonneg μ hc
      rw [← sub_eq_add_neg,sub_nonneg]
      gcongr
      linarith))
  | succ n ih =>
    rcases hc.eq_or_lt with rfl | pos
    · rw [from_zero]; exact zero_le
    let R := Real.exp (18/ε+n*ε^2)
    have hp := pot_nonneg μ ε pos.le
    have hR : 0<R := Real.exp_pos _
    rw [score,Nat.cast_succ,show 18/ε+((n:ℝ)+1)*ε^2=(18/ε+n*ε^2)+ε^2 by ring,
      Real.exp_add,mul_right_comm]
    by_cases hr : (ε+mass μ c)^2 ≤ 9*(∫ x, gain c x ∂μ)
    · have step (x : ℝ≥0) : potential μ ε (move c x) ≤ potential μ ε c := by
        by_cases hx : (x:ℝ)≤c
        · exact (affordable μ he pos x hx).2 hr
        · rw [move,if_neg hx]
          simpa [potential] using hp
      have next (x y : ℝ≥0) :
          potential μ ε (max (move c x) (move c y)) ≤ potential μ ε c := by
        rcases le_total (move c x) (move c y) with h|h
        · rw [max_eq_right h]; exact step y
        · rw [max_eq_left h]; exact step x
      calc
        _ ≤ ∫⁻ _x : ℝ≥0, ∫⁻ _y : ℝ≥0, ENNReal.ofReal (R*potential μ ε c) ∂μ ∂μ := by
          apply lintegral_mono
          intro x
          apply lintegral_mono
          intro y
          exact (ih _ (le_max_of_le_left (move_nonneg pos.le x))).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (next x y) hR.le))
        _ ≤ _ := by
          simp only [lintegral_const,measure_univ,mul_one]
          apply ENNReal.ofReal_le_ofReal
          exact le_mul_of_one_le_right (mul_nonneg hR.le hp) (Real.one_le_exp_iff.mpr (sq_nonneg ε))
    · refine le_trans (pair_average μ (A:=R*potential μ ε c) pos (mul_nonneg hR.le hp)
        (fun x y => score μ n (max (move c x) (move c y))) ?_) ?_
      · intro x y
        apply (ih _ (le_max_of_le_left (move_nonneg pos.le x))).trans
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ordinary_step μ he pos x y) hR.le
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (risk_dominates μ pos hr)
          (mul_nonneg hR.le hp))

theorem score_upper {ε : ℝ} (he : 0<ε) (n : ℕ) :
    score μ n 1 ≤ ENNReal.ofReal (Real.exp (18/ε+n*ε^2)) := by
  apply (score_potential μ he n 1 (by norm_num)).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  rw [potential,one_mul,Real.exp_le_one_iff]
  have hm := mass_nonneg μ (by norm_num : (0:ℝ) ≤ 1)
  exact neg_nonpos.mpr (by positivity)

/-- At every horizon n ≤ k³ the optimal expected score is at most exp(19k). -/
theorem cube_upper {k n : ℕ} (hk : 0<k) (hn : n≤k^3) :
    score μ n 1 ≤ ENNReal.ofReal (Real.exp (19*k)) := by
  apply (score_upper μ (ε:=1/k) (by positivity) n).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hn' : (n:ℝ)≤k^3 := by exact_mod_cast hn
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  field_simp
  linarith

#print axioms cube_upper
end
end NumberMaster.Paired

namespace NumberMaster.Paired.Ladder
open Finset MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- One ordinary ticket supplies a unit offer. Each of the k special tickets
supplies an offer on a successive dyadic scale, beginning with 1. -/
def offer {k : ℕ} : Fin (k+1) → ℝ≥0 := Fin.cases 1 fun i => 2^i.val
def weight (k : ℕ) (q : ℝ) : Fin (k+1) → ℝ := Fin.cases (1-k*q) (fun _ => q)
def law (k : ℕ) (q : ℝ) : Measure ℝ≥0 :=
  ∑ i : Fin (k+1), ENNReal.ofReal (weight k q i) • Measure.dirac (offer i)

def avg (k : ℕ) (q : ℝ) (g : Fin (k+1) → ℝ) := ∑ i, weight k q i * g i

theorem weight_sum (k : ℕ) (q : ℝ) : ∑ i, weight k q i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [weight]

theorem weight_nn {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1) (i : Fin (k+1)) :
    0 ≤ weight k q i := by
  cases i using Fin.cases <;> simp [weight,hq,hp]

theorem prob_law {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1) :
    IsProbabilityMeasure (law k q) := by
  constructor
  simp only [law,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nn hq hp i), weight_sum, ENNReal.ofReal_one]

private theorem ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

private theorem avg_le {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1)
    (g : Fin (k+1) → ℝ) (F : ℝ≥0 → ℝ≥0∞)
    (hg : ∀ i, ENNReal.ofReal (g i) ≤ F (offer i)) :
    ENNReal.ofReal (avg k q g) ≤ ∫⁻ x, F x ∂law k q := by
  rw [law,lintegral_finsetSum_measure]
  apply (ofReal_sum _ _).trans
  apply sum_le_sum
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (weight_nn hq hp i)]
  exact mul_le_mul_right (hg i) _

theorem avg_const (k : ℕ) (q a : ℝ) : avg k q (fun _ => a) = a := by
  rw [avg,← sum_mul,weight_sum,one_mul]

def special {k : ℕ} (i : Fin (k+1)) : ℝ := if i = 0 then 0 else 1

def skip {k : ℕ} (j : Fin k) (i : Fin (k+1)) : ℝ := if i = j.succ then 0 else 1

theorem avg_special (k : ℕ) (q : ℝ) : avg k q special = k*q := by
  rw [avg,Fin.sum_univ_succ]
  simp [special,weight]

theorem avg_skip {k : ℕ} (q : ℝ) (j : Fin k) : avg k q (skip j) = 1-q := by
  have eq (i : Fin (k+1)) :
      weight k q i * skip j i = weight k q i - if i=j.succ then weight k q i else 0 := by
    by_cases h : i=j.succ <;> simp [skip,h]
  simp_rw [avg,eq,sum_sub_distrib,weight_sum]
  simp [weight]

private theorem avg_affine {k : ℕ} (q A B C : ℝ) (f g : Fin (k+1) → ℝ) :
    avg k q (fun i => A-B*f i-C*g i) = A-B*avg k q f-C*avg k q g := by
  unfold avg
  simp only [mul_sub, sum_sub_distrib,← sum_mul,weight_sum,one_mul]
  rw [mul_sum,mul_sum]
  apply congrArg₂ (· - ·)
  · apply congrArg (A - ·)
    apply sum_congr rfl; intros; ring
  · apply sum_congr rfl; intros; ring

private theorem one_turn {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1)
    (j : Fin k) (A B C : ℝ) (F : ℝ≥0 → ℝ≥0 → ℝ≥0∞)
    (h : ∀ i l, ENNReal.ofReal (A-B*special i*special l-C*skip j i) ≤
      F (offer (k:=k) i) (offer (k:=k) l)) :
    ENNReal.ofReal (A-B*(k*q)^2-C*(1-q)) ≤ ∫⁻ x, ∫⁻ y, F x y ∂law k q ∂law k q := by
  have e : A-B*(k*q)^2-C*(1-q) =
      avg k q (fun i => A-(B*(k*q))*special i-C*skip j i) := by
    rw [avg_affine,avg_special,avg_skip]; ring
  rw [e]
  apply avg_le hq hp
  intro i
  have ey : A-B*(k*q)*special i-C*skip j i =
      avg k q (fun l => A-B*special i*special l-(C*skip j i)*(fun _ => (1:ℝ)) l) := by
    rw [avg_affine,avg_special,avg_const]; ring
  rw [ey]
  apply avg_le hq hp
  intro l
  simpa only [mul_one] using h i l

private theorem reaches {k : ℕ} (j : Fin k) {c : ℝ} (hc : (2:ℝ)^j.val≤c) :
    2*(2:ℝ)^j.val ≤ move c (offer j.succ) := by
  have h : (offer j.succ : ℝ) = (2:ℝ)^j.val := by simp [offer]
  rw [move,if_pos (h.trans_le hc),h]
  linarith

/-- Failure to double capital in b turns has two possible causes. Both
tickets were special on some turn, or the first draw missed j on every turn. -/
private theorem block {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1) (hq' : q≤1)
    (j : Fin k) (n : ℕ) (V : ℝ) (hV : 0≤V)
    (base : ∀ c : ℝ, 2*(2:ℝ)^j.val ≤ c → ENNReal.ofReal V ≤ score (law k q) n c)
    (b : ℕ) (c : ℝ) (hc : (2:ℝ)^j.val≤c) :
    ENNReal.ofReal (V*(1-b*(k*q)^2) -
      V*(1-q)^b*(if 2*(2:ℝ)^j.val≤c then 0 else 1)) ≤ score (law k q) (b+n) c := by
  induction b generalizing c with
  | zero =>
    split_ifs with e
    · simpa using base c e
    · simp
  | succ b ih =>
    have hb : 0≤(1-q)^b := pow_nonneg (by linarith) _
    let d : ℝ := if 2*(2:ℝ)^j.val≤c then 0 else 1
    have hd : 0≤d := by unfold d; split <;> norm_num
    rw [show b+1+n=(b+n)+1 by omega,score]
    have e : V*(1-((b+1:ℕ):ℝ)*(k*q)^2)-V*(1-q)^(b+1)*d =
        V*(1-b*(k*q)^2)-V*(k*q)^2-(V*(1-q)^b*d)*(1-q) := by
      rw [Nat.cast_succ,pow_succ]; ring
    rw [e]
    apply one_turn hq hp j
    intro i l
    let z := max (move c (offer i)) (move c (offer l))
    have u : (1:ℝ) ≤ 2^j.val := one_le_pow₀ (by norm_num)
    have stay : i=0 ∨ l=0 → c≤z := by
      have h0 : c ≤ move c (offer (0:Fin (k+1))) := by
        simp [offer,move,u.trans hc]
      rintro (rfl|rfl)
      · exact le_max_of_le_left h0
      · exact le_max_of_le_right h0
    by_cases h : i=0 ∨ l=0
    · have hs := stay h
      apply le_trans _ (ih z (hc.trans hs))
      apply ENNReal.ofReal_le_ofReal
      have hzero : V*special i*special l=0 := by
        rcases h with h|h <;> simp [h,special]
      rw [hzero,sub_zero,mul_assoc (V*(1-q)^b)]
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV hb)
      by_cases hz : 2*(2:ℝ)^j.val≤z
      · rw [if_pos hz]
        exact mul_nonneg hd (by unfold skip; split <;> norm_num)
      · have ht : ¬ 2*(2:ℝ)^j.val≤c := fun h => hz (h.trans hs)
        have ne : i ≠ j.succ := by
          intro he
          apply hz
          apply le_max_of_le_left
          rw [he]
          exact reaches j hc
        simp [hz,d,ht,skip,ne]
    · have hi : i≠0 := fun e => h (Or.inl e)
      have hl : l≠0 := fun e => h (Or.inr e)
      have s : 0≤skip j i := by unfold skip; split <;> norm_num
      rw [show special i=1 by simp [special,hi],show special l=1 by simp [special,hl],mul_one,mul_one]
      rw [ENNReal.ofReal_of_nonpos (by
        have a : 0≤V*b*(k*q)^2 := by positivity
        have y : 0≤V*(1-q)^b*d*skip j i := by positivity
        linarith)]
      exact zero_le

private theorem constant_le {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1)
    (v : ℝ) (F : ℝ≥0 → ℝ≥0∞) (h : ∀ i, ENNReal.ofReal v ≤ F (offer (k:=k) i)) :
    ENNReal.ofReal v ≤ ∫⁻ x, F x ∂law k q := by
  simpa only [avg_const] using avg_le hq hp (fun _ => v) F h

private theorem top_safe {k : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1)
    (n : ℕ) (c : ℝ) (hc : (2:ℝ)^k ≤ c) :
    ENNReal.ofReal ((2:ℝ)^k) ≤ score (law k q) n c := by
  induction n generalizing c with
  | zero => exact ENNReal.ofReal_le_ofReal hc
  | succ n ih =>
    rw [score]
    apply constant_le hq hp
    intro i
    apply constant_le hq hp
    intro l
    apply ih
    apply le_max_of_le_left
    have ht : (offer i : ℝ) ≤ (2:ℝ)^k := by
      cases i using Fin.cases with
      | zero => simpa [offer] using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k))
      | succ i =>
        simp only [offer,Fin.cases_succ,NNReal.coe_pow,NNReal.coe_ofNat]
        exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    rw [move,if_pos (ht.trans hc)]
    exact hc.trans (le_add_of_nonneg_right (offer i).property)

/-- One block succeeds with probability at least 3/4. No independence
between the two causes of failure is required. -/
private theorem block_rate {q : ℝ} {k B : ℕ} (hq : 0≤q) (hq' : q≤1)
    (hB : (B:ℝ)*q=8) (hr : (B:ℝ)*(k*q)^2=1/8) :
    3/4 ≤ 1-(B:ℝ)*(k*q)^2-(1-q)^B := by
  have h : (1+(B:ℝ)*q)*(1-q)^B ≤ 1 := by
    have a : 0≤1-q := by linarith
    calc
      _ ≤ (1+q)^B*(1-q)^B := mul_le_mul_of_nonneg_right
        (one_add_mul_le_pow (by linarith : -2 ≤ q) B) (pow_nonneg a B)
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by positivity) (by nlinarith)
  rw [hB] at h
  linarith

private theorem climb {k B : ℕ} {q : ℝ} (hq : 0≤q) (hp : k*q≤1) (hq' : q≤1)
    (hr : 3/4 ≤ 1-(B:ℝ)*(k*q)^2-(1-q)^B) (extra : ℕ)
    (r j : ℕ) (h : j+r=k) (c : ℝ) (hc : (2:ℝ)^j ≤ c) :
    ENNReal.ofReal ((3/4:ℝ)^r * 2^k) ≤ score (law k q) (B*r+extra) c := by
  induction r generalizing j c with
  | zero =>
    simp only [add_zero] at h
    subst j
    simpa using top_safe hq hp extra c hc
  | succ r ih =>
    let V : ℝ := (3/4:ℝ)^r * 2^k
    have hv : 0≤V := by unfold V; positivity
    let i : Fin k := ⟨j,by omega⟩
    have hbase (z : ℝ) (hz : 2*(2:ℝ)^i.val ≤ z) :
        ENNReal.ofReal V ≤ score (law k q) (B*r+extra) z := by
      apply ih (j+1) (by omega) z
      rw [pow_succ',show j=i.val from rfl]
      exact hz
    rw [Nat.mul_succ, show B*r+B+extra=B+(B*r+extra) by omega]
    apply le_trans _ (block hq hp hq' i _ V hv hbase B c hc)
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ,show (3/4:ℝ)^r * (3/4) * 2^k = 3/4*V by unfold V; ring]
    have hw : 0≤V*(1-q)^B := mul_nonneg hv (pow_nonneg (by linarith) B)
    have h0 := mul_le_mul_of_nonneg_right hr hv
    split <;> linarith

/-- With at least 512 k³ turns we can afford k doubling stages. -/
theorem cube_lower {k n : ℕ} (hk : 0<k) (hn : 512*k^3 ≤ n) :
    ∃ μ : Measure ℝ≥0, IsProbabilityMeasure μ ∧
      ENNReal.ofReal ((3/2:ℝ)^k) ≤ score μ n 1 := by
  let B := 512*k^2
  let q : ℝ := 1/(64*(k:ℝ)^2)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : 0≤q := by unfold q; positivity
  have hp : (k:ℝ)*q ≤ 1 := by
    unfold q
    field_simp
    linarith
  have hq' : q ≤ 1 := le_trans (le_mul_of_one_le_left hq hk') hp
  have hb : (B:ℝ)*q=8 := by unfold B q; push_cast; field_simp; ring
  have hr : (B:ℝ)*(k*q)^2=1/8 := by unfold B q; push_cast; field_simp; ring
  refine ⟨law k q,prob_law hq hp,?_⟩
  have hkB : B*k≤n := by unfold B; convert hn using 1; ring
  have ht := climb hq hp hq' (block_rate hq hq' hb hr) (n-B*k) k 0 (by omega) 1 (by simp)
  rw [Nat.add_sub_of_le hkB,← mul_pow,show (3/4:ℝ)*2=3/2 by norm_num] at ht
  exact ht

#print axioms cube_lower
end
end NumberMaster.Paired.Ladder

namespace NumberMaster.Paired
open MeasureTheory
open scoped ENNReal NNReal

/-- Matching stretched exponential bounds for arbitrary iid offer laws.
For every horizon between successive multiples 512 k³ and 512 (k+1)³,
the optimum is at least (3/2)^k and at most exp(152(k+1)). -/
theorem paired_growth {k n : ℕ} (hk : 0<k)
    (hlo : 512*k^3 ≤ n) (hhi : n ≤ 512*(k+1)^3) :
    (∃ μ : Measure ℝ≥0, IsProbabilityMeasure μ ∧
      ENNReal.ofReal ((3/2:ℝ)^k) ≤ score μ n 1) ∧
    (∀ μ : Measure ℝ≥0, IsProbabilityMeasure μ →
      score μ n 1 ≤ ENNReal.ofReal (Real.exp (152*(k+1)))) := by
  refine ⟨Ladder.cube_lower hk hlo, ?_⟩
  intro μ hμ
  have hh : n ≤ (8*(k+1))^3 := by rw [mul_pow]; exact hhi
  apply (cube_upper μ (by positivity) hh).trans
  push_cast
  exact le_of_eq (by ring_nf)

#print axioms paired_growth
end NumberMaster.Paired
