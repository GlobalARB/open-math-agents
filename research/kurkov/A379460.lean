import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# The first column of Kurkov's array A379460

Kurkov's recurrence and question are recorded at https://mathoverflow.net/q/481674.
For A006351 we use its classical exponential generating function, the inverse
under composition of 2 log(1+X) − X (Brian Drake, thesis, Example 1.5.1).
The proof below derives the coefficient identity directly from the two definitions.
-/

namespace OEIS.A379460

open PowerSeries
open scoped PowerSeries

/-- Each row of Kurkov's array is computed from its predecessor. -/
def nextRow (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0 + v 1
  | k+1 => nextRow v k + (k+2) * (v (k+1) + v (k+2))

def A : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n+1 => nextRow (A n)

/-- The function whose compositional inverse is the classical EGF for A006351. -/
noncomputable def networkInverse : ℚ⟦X⟧ := log ℚ + log ℚ - X

private theorem networkInverse_linear : coeff 1 networkInverse = 1 := by
  simp [networkInverse]

noncomputable def networkEGF : ℚ⟦X⟧ :=
  networkInverse.substInvOfIsUnit (networkInverse_linear ▸ isUnit_one)

/-- The A006351 labeled series-parallel network numbers, via their classical EGF. -/
noncomputable def networks (m : ℕ) : ℚ := m.factorial * coeff m networkEGF

private noncomputable def row (n : ℕ) : ℚ⟦X⟧ := mk fun k => (A n k : ℚ)
private noncomputable def speed : ℚ⟦X⟧ := (1+X)*mk 1
private noncomputable abbrev D := derivative ℚ

private theorem log_derivative_denominator : (1+X) * D (log ℚ) = 1 := by
  rw [deriv_log]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [add_mul]
  | succ n => simp [add_mul, pow_succ]

private theorem inverse_speed : D networkInverse * speed = 1 := by
  have h := log_derivative_denominator
  calc
    D networkInverse * speed =
        (((1+X)*D (log ℚ)) + ((1+X)*D (log ℚ)) - (1+X)) * mk 1 := by
          simp [networkInverse, speed]; ring
    _ = (1-X) * mk 1 := by rw [h]; ring
    _ = 1 := (mul_comm _ _).trans (mk_one_mul_one_sub_eq_one ℚ)

private theorem networkEGF_zero : constantCoeff networkEGF = 0 := by simp [networkEGF]

private theorem can_subst : HasSubst networkEGF := HasSubst.of_constantCoeff_zero' networkEGF_zero

private theorem networkEGF_derivative : D networkEGF = speed.subst networkEGF := by
  have h : networkInverse.subst networkEGF = X :=
    subst_substInvOfIsUnit_right _ (by simp [networkInverse]) _
  have hd : (D networkInverse).subst networkEGF * D networkEGF = 1 := by
    simpa only [derivative_subst can_subst, derivative_X] using congrArg D h
  have hprod : (D networkInverse).subst networkEGF * speed.subst networkEGF = 1 := by
    rw [← subst_mul can_subst, inverse_speed, ← coe_substAlgHom can_subst, map_one]
  calc
    D networkEGF = ((D networkInverse).subst networkEGF * speed.subst networkEGF) * D networkEGF :=
      by rw [hprod, one_mul]
    _ = ((D networkInverse).subst networkEGF * D networkEGF) * speed.subst networkEGF := by ring
    _ = _ := by rw [hd, one_mul]

private theorem row_rec (n : ℕ) : (1-X)*row (n+1) = D ((1+X)*row n) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_derivative]
  simp only [add_mul, sub_mul, one_mul, map_sub, map_add, coeff_succ_X_mul]
  cases k with
  | zero => simp [row, A, nextRow, add_comm]
  | succ k =>
    rw [coeff_succ_X_mul]
    simp only [row, coeff_mk]
    change (↑(nextRow (A n) (k + 1)) : ℚ) - ↑(nextRow (A n) k) = _
    rw [nextRow]
    push_cast
    ring

private theorem lifted_row_rec (n : ℕ) :
    (1+X)*row (n+1) = D ((1+X)*row n) * speed := by
  calc
    _ = ((1-X)*row (n+1))*speed := by
      unfold speed
      calc
        _ = ((mk 1 : ℚ⟦X⟧)*(1-X))*((1+X)*row (n+1)) := by rw [mk_one_mul_one_sub_eq_one, one_mul]
        _ = _ := by ring
    _ = _ := by rw [row_rec]

private theorem iterate_row (n : ℕ) :
    D^[n+1] networkEGF = ((1+X)*row n).subst networkEGF := by
  induction n with
  | zero =>
    have hr : row 0 = mk (1 : ℕ → ℚ) := by ext k; simp [row, A]
    simpa [hr, speed] using networkEGF_derivative
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_subst can_subst, networkEGF_derivative,
      lifted_row_rec, subst_mul can_subst]

private theorem constant_subst (p : ℚ⟦X⟧) :
    constantCoeff (p.subst networkEGF) = constantCoeff p := by
  have h : constantCoeff (p-C (constantCoeff p)) = 0 := by simp
  have hh := constantCoeff_subst_eq_zero networkEGF_zero _ h
  rw [← PowerSeries.constantCoeff_eq] at hh
  have hc : constantCoeff (MvPowerSeries.C (σ := Unit) (constantCoeff p)) = constantCoeff p :=
    by change constantCoeff (C (constantCoeff p)) = _; simp
  simpa [subst_sub can_subst, sub_eq_zero, hc] using hh

/-- Mikhail Kurkov's A379460 (Dec. 2024): its first column is A006351 shifted by one. -/
theorem first_column (n : ℕ) : (A n 0 : ℚ) = networks (n+1) := by
  have h := congrArg (constantCoeff (R := ℚ)) (iterate_row n)
  rw [constantCoeff_iterate_derivative, constant_subst] at h
  simpa [row, networks] using h.symm


end OEIS.A379460
