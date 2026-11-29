import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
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

namespace GlobalARB.CycleBridge
open Equiv Equiv.Perm Finset

variable {α : Type} [Fintype α] [DecidableEq α]

private def rank (f : Perm α) : ℤ := (f.cycleType.sum : ℤ) - f.cycleType.card

private theorem rank_mul {f g : Perm α} (h : f.Disjoint g) :
    rank (f*g) = rank f + rank g := by simp [rank,h.cycleType_mul]; ring

private theorem rank_remove_mul {f g : Perm α} (h : f.Disjoint g) (x : α) (hx : f x ≠ x)
    (hrec : rank (swap x (f x) * f) = rank f - 1) :
    rank (swap x ((f*g) x) * (f*g)) = rank (f*g)-1 := by
  have hgx : g x = x := (h x).resolve_left hx
  have hgfx : g (f x) = f x := (h (f x)).resolve_left (f.injective.ne hx)
  have hs : (swap x (f x)).Disjoint g := by
    intro z
    by_cases hzx : z=x
    · exact Or.inr (hzx ▸ hgx)
    by_cases hzfx : z=f x
    · exact Or.inr (hzfx ▸ hgfx)
    exact Or.inl (swap_apply_of_ne_of_ne hzx hzfx)
  rw [Perm.mul_apply,hgx,← mul_assoc,rank_mul (hs.mul_left h),rank_mul h,hrec]
  ring

private theorem rank_remove (f : Perm α) (x : α) (hx : f x ≠ x) :
    rank (swap x (f x) * f) = rank f - 1 := by
  induction f using Equiv.Perm.cycle_induction_on generalizing x with
  | base_one => simp at hx
  | base_cycles f hf =>
    by_cases hh : f (f x) = x
    · have he := hf.eq_swap_of_apply_apply_eq_self hx hh
      have hes : swap x (f x) * f = 1 := by nth_rewrite 2 [he]; simp
      rw [hes]
      simp [rank, hf.cycleType, show #f.support = 2 by
        rw [he]; exact card_support_swap hx.symm]
    · have hc := hf.swap_mul hx hh
      have hs := support_swap_mul_eq f x hh
      have hm := Finset.card_erase_of_mem (mem_support.mpr hx)
      rw [Finset.sdiff_singleton_eq_erase] at hs
      have hcpos := Finset.card_pos.mpr ⟨x,mem_support.mpr hx⟩
      simp only [rank, hf.cycleType, hc.cycleType, Multiset.sum_singleton,
        Multiset.card_singleton, Nat.cast_one,hs,hm]
      omega
  | induction_disjoint f g h _ ihf ihg =>
    by_cases hfx : f x = x
    · have hgx : g x ≠ x := by
        intro hh
        exact hx (by simp [Perm.mul_apply, hfx, hh])
      rw [h.commute.eq]
      exact rank_remove_mul h.symm x hgx (ihg x hgx)
    · exact rank_remove_mul h x hfx (ihf x hfx)

private def succEquiv (n : ℕ) : Fin n ≃ {i : Fin (n+1) // i ≠ 0} where
  toFun i := ⟨i.succ, i.succ_ne_zero⟩
  invFun i := i.val.pred i.property
  left_inv i := by simp
  right_inv i := by apply Subtype.ext; simp

private theorem undo_insertion (n : ℕ) (a : Fin (n+1)) (f : Perm (Fin n)) :
    swap 0 a * Equiv.Perm.decomposeFin.symm (a,f) = f.extendDomain (succEquiv n) := by
  apply Equiv.ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Perm.mul_apply,decomposeFin_symm_apply_zero,swap_apply_right]
    exact (Perm.extendDomain_apply_not_subtype f (succEquiv n) (fun h => h (rfl : (0 : Fin (n+1))=0))).symm
  · rw [Perm.mul_apply,decomposeFin_symm_apply_succ, swap_apply_self]
    exact (Perm.extendDomain_apply_image f (succEquiv n) i).symm

private theorem rank_insert (n : ℕ) (a : Fin (n+1)) (f : Perm (Fin n)) :
    rank (Equiv.Perm.decomposeFin.symm (a,f)) = rank f + (if a=0 then 0 else 1) := by
  have h := congrArg rank (undo_insertion n a f)
  have he : rank (f.extendDomain (succEquiv n)) = rank f := by
    simp only [rank,cycleType_extendDomain]
  rw [he] at h
  by_cases ha : a=0
  · subst a
    rw [Equiv.swap_self] at h
    change rank (1 * Equiv.Perm.decomposeFin.symm (0,f)) = rank f at h
    simpa using h
  · have hmove : (Equiv.Perm.decomposeFin.symm (a,f)) 0 ≠ 0 := by simpa using ha
    have hr := rank_remove _ 0 hmove
    rw [decomposeFin_symm_apply_zero,h] at hr
    simp [ha]
    omega

def cycles {n : ℕ} (f : Perm (Fin n)) : ℕ := f.partition.parts.card

private theorem cycles_rank {n : ℕ} (f : Perm (Fin n)) : (cycles f : ℤ) = n - rank f := by
  have h := f.sum_cycleType_le
  simp only [Fintype.card_fin] at h
  simp [cycles,rank,Equiv.Perm.parts_partition,←f.sum_cycleType, Nat.cast_sub h]
  ring

theorem cycles_insert {n : ℕ} (a : Fin (n+1)) (f : Perm (Fin n)) :
    cycles (Equiv.Perm.decomposeFin.symm (a,f)) = cycles f + (if a=0 then 1 else 0) := by
  have h := cycles_rank (Equiv.Perm.decomposeFin.symm (a,f))
  have h' := cycles_rank f
  rw [rank_insert] at h
  split_ifs at * <;> omega

private theorem stirling_sum_step (n : ℕ) (w : ℕ → ℚ) :
    (∑ k ∈ range (n+2), (Nat.stirlingFirst (n+1) k : ℚ)*w k) =
    (∑ k ∈ range (n+1), (n.stirlingFirst k : ℚ)*w (k+1)) +
    n * ∑ k ∈ range (n+1), (n.stirlingFirst k : ℚ)*w k := by
  have sh : (∑ k ∈ range (n+1), (n.stirlingFirst (k+1) : ℚ)*w (k+1)) +
      (n.stirlingFirst 0 : ℚ)*w 0 = ∑ k ∈ range (n+1), (n.stirlingFirst k : ℚ)*w k := by
    calc
      _ = ∑ k ∈ range (n+2), (n.stirlingFirst k : ℚ)*w k := (sum_range_succ' _ _).symm
      _ = _ := by rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
  have hz : (n : ℚ)*(n.stirlingFirst 0 : ℚ) = 0 := by cases n <;> simp
  rw [sum_range_succ']
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, sum_add_distrib,
    ← Finset.mul_sum]
  rw [←sh]
  ring_nf
  linear_combination -(w 0) * hz

theorem sum_by_cycle_count (n : ℕ) (w : ℕ → ℚ) :
    (∑ f : Perm (Fin n), w (cycles f)) =
      ∑ k ∈ range (n+1), (n.stirlingFirst k : ℚ)*w k := by
  induction n generalizing w with
  | zero =>
    have he (f : Perm (Fin 0)) : f=1 := Subsingleton.elim _ _
    simp [cycles,he,Equiv.Perm.parts_partition]
  | succ n ih =>
    rw [stirling_sum_step]
    have hr := Fintype.sum_equiv (Equiv.Perm.decomposeFin (n:=n))
      (fun f => w (cycles f)) (fun a => w (cycles (Equiv.Perm.decomposeFin.symm a)))
      (by intro x; simp)
    rw [hr,Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [cycles_insert, ↓reduceIte, add_zero, Fin.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ih w, ih (fun k => w (k+1))]

/-- The uniform-permutation, uniform-cycle mean equals the Heinz enumerator for every
positive number of points. -/
theorem semantic_eq_stirling (n : ℕ) :
    (∑ f : Perm (Fin (n+1)), (f.partition.parts.sum : ℚ)/f.partition.parts.card) /
      Fintype.card (Perm (Fin (n+1))) =
    (∑ j ∈ range (n+1), (Nat.stirlingFirst (n+1) (j+1) : ℚ)/(j+1)) / n.factorial := by
  have hs := sum_by_cycle_count (n+1) (fun k => (n+1 : ℚ)/k)
  simp only [cycles, Nat.Partition.parts_sum, Fintype.card_fin] at hs ⊢
  rw [show Fintype.card (Perm (Fin (n+1))) = (n+1).factorial by simp [Fintype.card_perm]]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hs, Finset.sum_range_succ']
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul]
  have ht : (∑ j ∈ range (n+1),
      (Nat.stirlingFirst (n+1) (j+1) : ℚ)*((n+1)/(j+1))) =
      (n+1)*∑ j ∈ range (n+1), (Nat.stirlingFirst (n+1) (j+1) : ℚ)/(j+1) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [ht]
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  field_simp

#print axioms semantic_eq_stirling

#print axioms cycles_insert
end GlobalARB.CycleBridge

namespace GlobalARB.RandomCycle

/-- Uniformly averaging actual permutation cycle partitions agrees at every positive
size with the Stirling enumerator used by A232193/A232248. -/
theorem semanticMean_eq_expectation (n : ℕ) (hn : 1 ≤ n) :
    semanticMean n = expectation n := by
  cases n with
  | zero => omega
  | succ n =>
    simpa only [semanticMean, expectation, weight, Nat.add_sub_cancel] using
      GlobalARB.CycleBridge.semantic_eq_stirling n

/-- Correct replacement for the published rational formula with the probability
experiment itself on the left. -/
theorem uniform_cycle_mean (n : ℕ) : semanticMean (n+1) =
    ∑ k ∈ Finset.range (n+1), cauchy k / k.factorial := by
  rw [semanticMean_eq_expectation (n+1) (by omega), expectation_eq_cauchy_sum]

theorem numerator_fails_after_index_repair : (semanticMean 16).num ≠ (proposed 16).num := by
  rw [semanticMean_eq_expectation 16 (by decide)]
  exact corrected_numerator_counterexample.2.2

theorem denominator_fails_after_index_repair : (semanticMean 17).den ≠ (proposed 17).den := by
  rw [semanticMean_eq_expectation 17 (by decide)]
  exact corrected_denominator_counterexample.2.2

#print axioms semanticMean_eq_expectation
#print axioms uniform_cycle_mean
#print axioms numerator_fails_after_index_repair
#print axioms denominator_fails_after_index_repair
end GlobalARB.RandomCycle
