import Mathlib

/-!
# Prime differences and OEIS A007921

Source: OEIS Foundation, https://oeis.org/A007921 (CC BY-SA 4.0).
Lean formalization: @GlobalARB.
-/

namespace OMA.S_oeis_a007921

/-- The conjectured characterization of A007921. The equation `q + k = p` represents
a gap of exactly `k` between two primes. For positive `k`, compositeness of `k + 2`
is equivalent to failure of primality. -/
theorem main : ∀ (k : ℕ) (_ : 0 < k),
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q + k = p) ↔ Odd k ∧ ¬ (k + 2).Prime := by
  sorry

end OMA.S_oeis_a007921
