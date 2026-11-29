import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum.Prime

/-! An explicit counterexample to the uniqueness clause in Justin Dehorty's
Unit Deficit Conjecture, in the "Future formalization targets" section of
https://github.com/jdehorty/erdos396/blob/main/docs/formal_verification_rationale.md .
The full four-term product satisfies the witness inequality. Exactly one
block term fails its individual test, and it fails at both 2 and 5. -/

namespace Erdos396UnitDeficit
open Finset

def IsWitness (k n : ℕ) : Prop := n.descFactorial (k+1) ∣ n.centralBinom

def FailsAt (m p : ℕ) : Prop := m.centralBinom.factorization p < m.factorization p

/-- The conjecture asserts both uniqueness of the failing barrier prime and an
exact one-unit valuation deficit there. -/
def UnitDeficitConjecture : Prop := ∀ k n : ℕ, 0 < k → k < n → IsWitness k n →
    ∀ j : ℕ, j ≤ k → ¬ (n-j) ∣ (n-j).centralBinom →
      ∃ p : ℕ, p.Prime ∧ p < 2*k+1 ∧
        (n-j).factorization p = (n-j).centralBinom.factorization p + 1 ∧
        ∀ q : ℕ, q.Prime → q < 2*k+1 → FailsAt (n-j) q → q = p

private theorem cert (a n : ℕ) (s : Finset ℕ) (e : ℕ → ℕ)
    (hfac : a = ∏ p ∈ s, p^e p) (hp : ∀ p ∈ s, p.Prime)
    (hc : ∀ p ∈ s, Nat.log p (n+n) < 40 ∧ e p ≤ ((Ico 1 40).filter
      (fun j => p^j ≤ n % p^j + n % p^j)).card) : a ∣ n.centralBinom := by
  rw [hfac, ← lcm_eq_prod (f := fun p => p^e p)]
  · apply Finset.lcm_dvd
    intro p hps
    obtain ⟨hl,hc'⟩ := hc p hps
    apply ((hp p hps).pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rwa [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' (hp p hps) hl]
  · intro p hps q hqs hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hne)

private def s : Finset ℕ := {2,3,5,7,11,19,29,31,41,193,739,23029,27817,29671,49481,153247}
private def e (p : ℕ) := if p=2 then 12 else if p=3 then 3 else if p=7 then 2 else 1

set_option maxHeartbeats 1000000 in
private theorem primes : ∀ p ∈ s, p.Prime := by norm_num [s]

theorem witness : IsWitness 3 45512673283 := by
  apply cert _ _ s e (by decide +kernel) primes
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem remaining_terms :
    (45512673283 : ℕ) ∣ Nat.centralBinom 45512673283 ∧
    (45512673282 : ℕ) ∣ Nat.centralBinom 45512673282 ∧
    (45512673281 : ℕ) ∣ Nat.centralBinom 45512673281 := by
  refine ⟨?_,?_,?_⟩
  · apply cert _ _ {7,11,19,29,153247} (fun p => if p=7 then 2 else 1)
      (by decide +kernel) (by norm_num)
    decide +kernel
  · apply cert _ _ {2,3,41,739,27817} (fun p => if p=3 then 3 else 1)
      (by decide +kernel) (by norm_num)
    decide +kernel
  · apply cert _ _ {31,29671,49481} (fun _ => 1)
      (by decide +kernel) (by norm_num)
    decide +kernel

private theorem local_supply (p a : ℕ) (hp : p.Prime)
    (he : Nat.log p (45512673280+45512673280) < 40 ∧ ((Ico 1 40).filter
      (fun j => p^j ≤ 45512673280 % p^j + 45512673280 % p^j)).card = a) :
    (Nat.centralBinom 45512673280).factorization p = a := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp he.1]
  exact he.2

theorem fails_at_both : FailsAt 45512673280 2 ∧ FailsAt 45512673280 5 := by
  have h2 := local_supply 2 10 Nat.prime_two (by decide +kernel)
  have h5 := local_supply 5 0 (by decide) (by decide +kernel)
  have v2 := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by decide : (45512673280 : ℕ) ≠ 0)).mp (by decide +kernel : 2^11 ∣ 45512673280)
  have v5 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization
    (by decide : (45512673280 : ℕ) ≠ 0)).mp (by decide +kernel : 5^1 ∣ 45512673280)
  unfold FailsAt
  omega

theorem not_unit_deficit : ¬ UnitDeficitConjecture := by
  intro h
  obtain ⟨h2,h5⟩ := fails_at_both
  have hng : ¬ (45512673280 : ℕ) ∣ Nat.centralBinom 45512673280 := by
    intro hd
    exact (Nat.not_le_of_gt h2) ((Nat.factorization_le_iff_dvd (by decide)
      (Nat.centralBinom_ne_zero _)).mpr hd 2)
  obtain ⟨p,_,_,_,hu⟩ := h 3 45512673283 (by decide) (by decide) witness 3 (by decide) hng
  have he2 := hu 2 Nat.prime_two (by decide) h2
  have he5 := hu 5 (by decide) (by decide) h5
  omega

/-- A second block supplies a genuine gap of two. The carry-diagnostic scanner
described by the author admits exactly one non-governor per block. This block
contains two, so its numerical gap concerns the unrestricted formulation. -/
private def sixPrimes : Finset ℕ := {2,3,5,7,17,23,79,131,251,277,463,769,1579,
  2549,3307,7187,10453,23917,88177,92461,154157}

private def sixExponent (p : ℕ) : ℕ :=
  if p=2 then 7 else if p=3 then 3 else if p=5 ∨ p=7 then 2 else 1

set_option maxHeartbeats 1000000 in
private theorem six_primes_prime : ∀ p ∈ sixPrimes, p.Prime := by norm_num [sixPrimes]

theorem six_term_witness : IsWitness 5 15283895765 := by
  apply cert _ _ sixPrimes sixExponent (by decide +kernel) six_primes_prime
  decide +kernel

private theorem local3 (m : ℕ) (h : Nat.log 3 (m+m) < 40 ∧ ((Ico 1 40).filter
    (fun j => 3^j ≤ m % 3^j + m % 3^j)).card = 0) :
    m.centralBinom.factorization 3 = 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' Nat.prime_three h.1]
  exact h.2

theorem gap_two : (15283895760 : ℕ).factorization 3 = 2 ∧
    (Nat.centralBinom 15283895760).factorization 3 = 0 := by
  refine ⟨?_,local3 _ (by decide +kernel)⟩
  have hr (j : ℕ) : 3^j ∣ 15283895760 ↔ j ≤ (15283895760 : ℕ).factorization 3 :=
    Nat.prime_three.pow_dvd_iff_le_factorization (by decide)
  have hlo := (hr 2).mp (by decide +kernel : 3^2 ∣ 15283895760)
  have hhi : ¬ 3 ≤ (15283895760 : ℕ).factorization 3 := fun hh =>
    (by decide +kernel : ¬ 3^3 ∣ 15283895760) ((hr 3).mpr hh)
  omega

theorem another_nongovernor_in_six : FailsAt 15283895763 3 := by
  have hz := local3 15283895763 (by decide +kernel)
  have hp := (Nat.prime_three.pow_dvd_iff_le_factorization
    (by decide : (15283895763 : ℕ) ≠ 0)).mp (by decide +kernel : 3^1 ∣ 15283895763)
  unfold FailsAt
  omega


end Erdos396UnitDeficit
