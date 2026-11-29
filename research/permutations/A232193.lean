import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! A232193 and A232248 concern the experiment that samples a uniform n-permutation
and then one of its cycles uniformly. Both entries state Heinz's 2013 exact
enumerator in unsigned Stirling numbers and Marcus's 2019 proposed partial sum.

After conditioning on k cycles, the expected length is n/k because the cycle
lengths sum to n. The number of permutations with k cycles is the unsigned
Stirling number of the first kind. This gives the enumerator below.
The signless Cauchy numbers of the second kind are the integrals of the rising
factorials on [0,1], or equivalently the unsigned Stirling sum below (A002657).
A091137 is the Hirzebruch product. -/
namespace GlobalARB.RandomCycle
open Finset

/-- The unnormalized sum of the reciprocal cycle counts in S_n. -/
def weight (n : ℕ) : ℚ := ∑ j ∈ range n, (n.stirlingFirst (j+1) : ℚ) / (j+1)

/-- The exact expected length from uniform permutation sampling followed by
uniform choice of a cycle. This is the source's 2013 Stirling enumerator. -/
def expectation (n : ℕ) : ℚ := weight n / (n-1).factorial

/-- The positive Cauchy number of the second kind. -/
def cauchy (n : ℕ) : ℚ := ∑ j ∈ range (n+1), (n.stirlingFirst j : ℚ) / (j+1)

/-- The Hirzebruch number A091137(n), with the empty product equal to one. -/
def hirzebruch (n : ℕ) : ℕ :=
  ∏ p ∈ (range (n+2)).filter Nat.Prime, p^(n/(p-1))

/-- A002657(k)/A091137(k) for 0 ≤ k < m. The published formula uses m=n+1. -/
def proposed (m : ℕ) : ℚ := ∑ k ∈ range m, ((cauchy k).num : ℚ) / hirzebruch k

private theorem weight_succ (n : ℕ) : weight (n+1) = n * weight n + cauchy n := by
  unfold weight cauchy
  simp only [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_div, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The correct all-orders identity uses the full rational Cauchy number,
including its denominator, and divides it by k!. -/
theorem expectation_eq_cauchy_sum (n : ℕ) : expectation (n+1) =
    ∑ k ∈ range (n+1), cauchy k / k.factorial := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold expectation
    simp only [Nat.add_sub_cancel, weight_succ (n+1), Nat.factorial_succ n, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hn : (n : ℚ)+1 ≠ 0 := by positivity
    field_simp

/-- The entry's literal inclusive cutoff already gives incorrect numerator and
denominator for the one-element permutation. -/
theorem literal_counterexample :
    (expectation 1).num = 1 ∧ (proposed 2).num = 3 ∧
    (expectation 1).den = 1 ∧ (proposed 2).den = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The corrected endpoint still gives the wrong numerator for n=16. -/
theorem corrected_numerator_counterexample :
    expectation 16 = (362555126427073 : ℚ) / 62768369664000 ∧
    proposed 16 = (351829706940823 : ℚ) / 62768369664000 ∧
    (expectation 16).num ≠ (proposed 16).num := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The denominators happen to agree at 16. At n=17 the corrected-endpoint
prediction for the denominator also fails. -/
theorem corrected_denominator_counterexample :
    expectation 17 = (14845854129333883 : ℚ) / 2462451425280000 ∧
    proposed 17 = (187526139743352979 : ℚ) / 32011868528640000 ∧
    (expectation 17).den ≠ (proposed 17).den := by decide +kernel

theorem not_marcus_numerator : ¬ ∀ n : ℕ, 0<n →
    (expectation n).num = (proposed (n+1)).num := by
  intro h
  have := h 1 (by decide)
  exact (by decide : (1 : ℤ) ≠ 3) (literal_counterexample.1 ▸ literal_counterexample.2.1 ▸ this)

theorem not_marcus_denominator : ¬ ∀ n : ℕ, 0<n →
    (expectation n).den = (proposed (n+1)).den := by
  intro h
  have := h 1 (by decide)
  exact (by decide : (1 : ℕ) ≠ 2) (literal_counterexample.2.2.1 ▸ literal_counterexample.2.2.2 ▸ this)

/-- Uniformly average over the actual permutations and then all of their cycles,
using Mathlib's cycle-length partition including fixed points. -/
noncomputable def semanticMean (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), (σ.partition.parts.sum : ℚ) / σ.partition.parts.card) /
    Fintype.card (Equiv.Perm (Fin n))

theorem semantic_one : semanticMean 1 = 1 := by
  classical
  have he (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
  unfold semanticMean
  simp [he, Equiv.Perm.parts_partition]


theorem semantic_rejects_published_formula : ¬ ∀ n : ℕ, 0<n →
    (semanticMean n).num = (proposed (n+1)).num ∧
    (semanticMean n).den = (proposed (n+1)).den := by
  intro h
  have hnum := (h 1 (by decide)).1
  rw [semantic_one] at hnum
  have hp := literal_counterexample.2.1
  change (1:ℤ) = (proposed 2).num at hnum
  omega

#print axioms semantic_rejects_published_formula
#print axioms expectation_eq_cauchy_sum
#print axioms corrected_numerator_counterexample
#print axioms corrected_denominator_counterexample
#print axioms not_marcus_numerator
#print axioms not_marcus_denominator
end GlobalARB.RandomCycle
