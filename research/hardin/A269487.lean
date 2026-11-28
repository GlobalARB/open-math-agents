import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Kotěšovec's asymptotic conjecture for Hardin's A269487

Count length-n words on 0,…,n. Record a value at each adjacent equality.
Two successive recorded values at distance one make the word illegal. A bad
word therefore determines two disjoint adjacent pairs. Given their positions,
retaining one letter and the direction of the unit step determines the other
three letters. The resulting upper bound on the rejected fraction tends to zero.

Source: the formula contributed to https://oeis.org/A269487 on 28 February 2016.
-/

namespace OEIS.A269487

abbrev Word (n : ℕ) := Fin n → Fin (n + 1)

/-- A repeat is recorded at the first of two consecutive equal symbols. -/
def repeats {n : ℕ} (w : Word n) (k : Fin n) : Prop :=
  ∃ h : k.val + 1 < n, w k = w ⟨k.val + 1, h⟩

/-- Distinct repeat values cannot come from overlapping pairs. -/
abbrev PositionPairs (n : ℕ) :=
  { p : Fin n × Fin n // p.1.val + 1 < p.2.val ∧ p.2.val + 1 < n }

private abbrev i {n : ℕ} (p : PositionPairs n) := p.1.1
private abbrev j {n : ℕ} (p : PositionPairs n) := p.1.2
private def iNext {n : ℕ} (p : PositionPairs n) : Fin n :=
  ⟨(i p).val + 1, lt_trans p.2.1 (j p).isLt⟩
private def jNext {n : ℕ} (p : PositionPairs n) : Fin n :=
  ⟨(j p).val + 1, p.2.2⟩

/-- Both indexed pairs are repeats, no repeat intervenes, and their values differ by one. -/
def forbiddenAt {n : ℕ} (p : PositionPairs n) (w : Word n) : Prop :=
  w (i p) = w (iNext p) ∧ w (j p) = w (jNext p) ∧
  ((w (i p)).val + 1 = (w (j p)).val ∨ (w (j p)).val + 1 = (w (i p)).val) ∧
  ∀ k : Fin n, i p < k → k < j p → ¬ repeats w k

def forbidden {n : ℕ} (w : Word n) : Prop := ∃ p : PositionPairs n, forbiddenAt p w

/-- Hardin's sequence A269487 counts accepted words of length n over 0 through n. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical exact Fintype.card { w : Word n // ¬ forbidden w }

private def omitted {n : ℕ} (p : PositionPairs n) : Finset (Fin n) :=
  {iNext p, j p, jNext p}

private theorem distinct_indices {n : ℕ} (p : PositionPairs n) :
    i p ≠ iNext p ∧ i p ≠ j p ∧ i p ≠ jNext p ∧
      iNext p ≠ j p ∧ iNext p ≠ jNext p ∧ j p ≠ jNext p := by
  have h := p.2.1
  simp only [ne_eq, Fin.ext_iff, iNext, jNext, i, j]
  omega

private theorem count_at {n : ℕ} (p : PositionPairs n) :
    @Fintype.card { w : Word n // forbiddenAt p w } (by classical infer_instance) ≤
      2 * (n+1)^(n-3) := by
  classical
  obtain ⟨hi₁, hi₂, hi₃, h₁₂, h₁₃, h₂₃⟩ := distinct_indices p
  let code (w : { w : Word n // forbiddenAt p w }) :
      Bool × (↥((omitted p)ᶜ) → Fin (n+1)) :=
    (decide ((w.1 (i p)).val + 1 = (w.1 (j p)).val), fun k => w.1 k.1)
  have hinj : Function.Injective code := by
    rintro ⟨w, hw⟩ ⟨v,hv⟩ heq
    have hbit : decide ((w (i p)).val + 1 = (w (j p)).val) =
        decide ((v (i p)).val + 1 = (v (j p)).val) := congrArg Prod.fst heq
    have hrest (k : Fin n) (hk : k ∉ omitted p) : w k = v k :=
      congrFun (congrArg Prod.snd heq) ⟨k, Finset.mem_compl.mpr hk⟩
    have hkeep : w (i p) = v (i p) := hrest _ (by simp [omitted, hi₁, hi₂, hi₃])
    obtain ⟨hwi, hwj, hwdir, _⟩ := hw
    obtain ⟨hvi, hvj, hvdir, _⟩ := hv
    have hjval : w (j p) = v (j p) := by
      apply Fin.ext
      have hh := congrArg Fin.val hkeep
      by_cases h : (w (i p)).val + 1 = (w (j p)).val
      · have hv : (v (i p)).val + 1 = (v (j p)).val := by simpa [h] using hbit.symm
        omega
      · have hv : ¬ (v (i p)).val + 1 = (v (j p)).val := by simpa [h] using hbit.symm
        omega
    apply Subtype.ext
    funext k
    by_cases hk : k ∈ omitted p
    · simp [omitted] at hk
      rcases hk with rfl | rfl | rfl
      · exact hwi.symm.trans (hkeep.trans hvi)
      · exact hjval
      · exact hwj.symm.trans (hjval.trans hvj)
    · exact hrest k hk
  have hthree : (omitted p).card = 3 := by simp [omitted, h₁₂, h₁₃, h₂₃]
  simpa [Fintype.card_fun, Finset.card_compl, hthree] using Fintype.card_le_of_injective code hinj

theorem count_bounds (n : ℕ) :
    a n ≤ (n+1)^n ∧ (n+1)^n - a n ≤ 2*n^2*(n+1)^(n-3) := by
  classical
  let Bad := { w : Word n // forbidden w }
  let Occ := (p : PositionPairs n) × { w : Word n // forbiddenAt p w }
  let forget (s : Occ) : Bad := ⟨s.2.1, s.1, s.2.2⟩
  have hsu : Function.Surjective forget := by
    rintro ⟨w, p, hp⟩
    exact ⟨⟨p, w, hp⟩, rfl⟩
  have hpair : Fintype.card (PositionPairs n) ≤ n^2 := by
    simpa [pow_two] using Fintype.card_le_of_injective
      (Subtype.val : PositionPairs n → Fin n × Fin n) Subtype.val_injective
  have hb : Fintype.card Bad ≤ 2*n^2*(n+1)^(n-3) := calc
    Fintype.card Bad ≤ Fintype.card Occ := Fintype.card_le_of_surjective forget hsu
    _ = ∑ p : PositionPairs n, Fintype.card { w : Word n // forbiddenAt p w } := Fintype.card_sigma
    _ ≤ ∑ _p : PositionPairs n, 2*(n+1)^(n-3) := Finset.sum_le_sum (fun p _ => count_at p)
    _ = Fintype.card (PositionPairs n) * (2*(n+1)^(n-3)) := by simp
    _ ≤ n^2 * (2*(n+1)^(n-3)) := Nat.mul_le_mul_right _ hpair
    _ = _ := by ring
  have htot : Fintype.card (Word n) = (n+1)^n := by simp [Word]
  have hsub : Fintype.card Bad ≤ (n+1)^n := by
    rw [← htot]
    exact Fintype.card_le_of_injective (Subtype.val : Bad → Word n) Subtype.val_injective
  have ha : a n = (n+1)^n - Fintype.card Bad := by
    simp only [a, Fintype.card_subtype_compl, htot, Bad]
  omega

open Filter Topology

theorem hardin_tendsto_of_rejection_bound (a : ℕ → ℕ)
    (h : ∀ n ≥ 4, a n ≤ (n + 1) ^ n ∧
      (n + 1) ^ n - a n ≤ 2 * n ^ 2 * (n + 1) * (n + 1) ^ (n - 4)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ n) atTop (𝓝 (Real.exp 1)) := by
  have hr : Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) + 1) ^ n) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 4] with n hn
      obtain ⟨ha, hd⟩ := h n hn
      have hb : n * ((n + 1) ^ n - a n) ≤ 2 * (n + 1) ^ n := calc
        _ ≤ n * (2 * n ^ 2 * (n + 1) * (n + 1) ^ (n - 4)) := Nat.mul_le_mul_left _ hd
        _ ≤ (2 * (n + 1) ^ 4) * (n + 1) ^ (n - 4) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        _ = 2 * (n + 1) ^ n := by rw [mul_assoc, ← pow_add, show 4 + (n - 4) = n by omega]
      have hbR : (n : ℝ) * (((n : ℝ) + 1) ^ n - (a n : ℝ)) ≤ 2 * ((n : ℝ) + 1) ^ n := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hb
        push_cast [Nat.cast_sub ha] at hcast
        exact hcast
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hp : 0 < ((n : ℝ) + 1) ^ n := by positivity
      apply (le_div_iff₀ hp).mpr
      field_simp
      nlinarith
    · filter_upwards [eventually_ge_atTop 4] with n hn
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (h n hn).1
  have he := hr.mul (Real.tendsto_one_add_div_pow_exp 1)
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n := by field_simp
  change (a n : ℝ) / ((n : ℝ) + 1) ^ n * (1 + 1 / (n : ℝ)) ^ n = _
  rw [hx, div_pow]
  field_simp

/-- Kotěšovec's 2016 conjecture for Hardin's A269487. -/
theorem asymptotic :
    Tendsto (fun n : ℕ => (a n : ℝ) / (Real.exp 1 * (n : ℝ)^n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)^n) atTop (𝓝 (Real.exp 1)) := by
    apply hardin_tendsto_of_rejection_bound
    intro n hn
    obtain ⟨ha, hb⟩ := count_bounds n
    refine ⟨ha, ?_⟩
    have hh : (n+1)^(n-3) = (n+1)^(n-4) * (n+1) := by
      rw [show n - 3 = (n - 4) + 1 by omega, pow_succ (n+1)]
    rw [hh] at hb
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hb
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h' := h.div_const (Real.exp 1)
  rw [div_self he] at h'
  convert h' using 1
  ext n
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]


end OEIS.A269487
