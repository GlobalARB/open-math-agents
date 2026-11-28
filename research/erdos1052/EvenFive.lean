import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# An obstruction to even exponents of 5 in Erdős problem 1052

Suppose 5 is the only odd prime whose square divides a unitary perfect number n,
and its exponent e is even. Every odd prime divisor of 5^e + 1 is 1 modulo 3.
Dirichlet's theorem and quadratic reciprocity then produce infinitely many forbidden
exponents outside any fixed collection of tests for odd multiples. Each residue class
with an even representative contains a full progression of forbidden exponents.
Arbitrarily long blocks of consecutive even forbidden exponents therefore recur. The product formula
for unitary perfect numbers is from reductions/Erdos1052.erdos_1052.R1.lean.
The uniform bound on the exponent of 2 in the assigned H2 remains open.
-/

namespace Erdos1052.EvenFive

-- The prime-factor lemma is from the merged R1.H2.R1.H1.R1 reduction.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

/-- The product formula lets 3 occur in at most one of the factors supplied by
distinct simple odd primes. The residue of (5^e + 1)/2 forces it to have none of
the exceptional prime divisors congruent to 2 modulo 3. -/
theorem prime_divisor_residue {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (evenFive : Even (n.factorization 5)) {q : ℕ} (prime : q.Prime) (odd : q ≠ 2)
    (divides : q ∣ 5 ^ n.factorization 5 + 1) : q % 3 = 1 := by
  classical
  let e := n.factorization 5
  let M := (5 ^ e + 1) / 2
  have npos := perfect.2
  have h5sq := ((repeated 5).mpr rfl).2.2
  have h5n : 5 ∣ n := (by decide : 5 ∣ 5 ^ 2).trans h5sq
  have h5p : Nat.Prime 5 := by decide
  have he : 0 < e := h5p.factorization_pos_of_dvd npos.ne' h5n
  have h4 : 5 ^ e ≡ 1 [MOD 4] := by
    simpa using (show 5 ≡ 1 [MOD 4] by decide).pow e
  have h3 : 5 ^ e ≡ 1 [MOD 3] := by
    obtain ⟨k, hk⟩ := evenFive
    change 5 ^ n.factorization 5 ≡ 1 [MOD 3]
    rw [hk, ← two_mul, pow_mul]
    simpa using (show 5 ^ 2 ≡ 1 [MOD 3] by decide).pow k
  change 5 ^ e % 4 = 1 at h4
  change 5 ^ e % 3 = 1 at h3
  have halfEq : 2 * M = 5 ^ e + 1 := by dsimp [M]; omega
  have halfOdd : M % 2 = 1 := by omega
  have halfResidue : M % 3 = 1 := by omega
  have noFive : ¬ 5 ∣ M := by
    have hpow : 5 ∣ 5 ^ e := dvd_pow_self _ he.ne'
    intro h
    have htotal : 5 ∣ 5 ^ e + 1 := halfEq ▸ dvd_mul_of_dvd_right h 2
    omega
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have product : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect
  have halfDvd : M ∣ n := by
    have hd := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨h5p, h5n, npos.ne'⟩)
    change (1 + 5 ^ e) ∣ _ at hd
    rw [product, Nat.add_comm, ← halfEq] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have qM : q ∣ M := by
    change q ∣ 5 ^ e + 1 at divides
    rw [← halfEq] at divides
    exact (prime.dvd_mul.mp divides).resolve_left fun h =>
      odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have q3 : q % 3 ≠ 0 := by
    intro hz
    have := (Nat.dvd_of_mod_eq_zero hz).trans qM
    omega
  by_contra! hq
  have qr : q % 3 = 2 := by omega
  obtain ⟨k, hk⟩ := (show ∃ k, M = q * k from qM)
  have kr : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, qr] at halfResidue
    omega
  obtain ⟨r, rp, rk, rr⟩ := exists_prime_mod3 k kr
  have rM : r ∣ M := hk ▸ dvd_mul_of_dvd_right rk q
  have simple (p : ℕ) (pp : p.Prime) (hd : p ∣ M) : n.factorization p = 1 := by
    have pn := hd.trans halfDvd
    have pos := pp.factorization_pos_of_dvd npos.ne' pn
    by_contra neq
    have sq := (pp.pow_dvd_iff_le_factorization npos.ne').mpr (by omega : 2 ≤ n.factorization p)
    have p2 : p ≠ 2 := by rintro rfl; omega
    exact noFive (((repeated p).mp ⟨pp, p2, sq⟩) ▸ hd)
  have distinct : q ≠ r := by
    rintro rfl
    have squareDvd : q ^ 2 ∣ n := by
      apply dvd_trans _ halfDvd
      rw [hk, sq]
      exact mul_dvd_mul_left q rk
    exact noFive (((repeated q).mp ⟨prime, odd, squareDvd⟩) ▸ qM)
  have twoFactors : f q * f r ∣ 2 * n := by
    rw [← product]
    have sub : ({q, r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨prime.mem_primeFactors (qM.trans halfDvd) npos.ne',
        Finset.singleton_subset_iff.mpr (rp.mem_primeFactors (rM.trans halfDvd) npos.ne')⟩
    simpa [Finset.prod_pair distinct] using
      Finset.prod_dvd_prod_of_subset ({q, r} : Finset ℕ) n.primeFactors f sub
  have fq : 3 ∣ f q := by simp only [f, simple q prime qM, pow_one]; omega
  have fr : 3 ∣ f r := by simp only [f, simple r rp rM, pow_one]; omega
  have nine : 9 ∣ 2 * n := (mul_dvd_mul fq fr).trans twoFactors
  have nineN := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left nine
  exact (by decide : 3 ≠ 5) ((repeated 3).mp ⟨Nat.prime_three, by decide, nineN⟩)

private theorem five_half_power (q : ℕ) (hq : q.Prime) (ho : Odd q) (h15 : q % 15 = 2) :
    q ∣ 5 ^ ((q - 1) / 2) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (5 : ℕ).Prime := ⟨by decide⟩
  have hq2 := Nat.odd_iff.mp ho
  have h5 : (q : ℤ) % 5 = 2 := by omega
  have hls : legendreSym q 5 = -1 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := q) (by decide) (by omega),
      legendreSym.mod 5 q]
    change legendreSym 5 ((q : ℤ) % 5) = -1
    rw [h5]
    norm_num
  have hE := legendreSym.eq_pow q (5 : ℤ)
  rw [hls] at hE
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  rw [show (q - 1) / 2 = q / 2 by omega]
  have he : (5 : ZMod q) ^ (q / 2) = -1 := by simpa using hE.symm
  simp [he]

/-- Dirichlet supplies prime witnesses with a prescribed residue modulo 15 and
an arbitrarily large power of two dividing their predecessor. -/
private theorem prime_witnesses (B N : ℕ) :
    ∃ e > N, Even e ∧ (2 * e + 1).Prime ∧ (2 * e + 1) % 15 = 2 ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ B → e % (2 * d) ≠ d := by
  let x : ℕ := 2 ^ (4 * B + 3)
  have hx : 2 * x = 16 ^ (B + 1) := calc
    2 * x = 2 ^ ((4 * B + 3) + 1) := (pow_succ' _ _).symm
    _ = 2 ^ (4 * (B + 1)) := by congr 1
    _ = 16 ^ (B + 1) := by rw [pow_mul]; norm_num
  have hmod : Nat.ModEq 15 (2 * x) 1 := by
    rw [hx]
    simpa using (show Nat.ModEq 15 16 1 by decide).pow (B + 1)
  have hr : Nat.ModEq 15 (2 * x + 1) 2 := hmod.add_right 1
  have hc15 : (2 * x + 1).Coprime 15 := by
    have hz : (2 * x + 1) % 15 = 2 := hr
    apply (ZMod.coprime_mod_iff_coprime _ _).mp
    rw [hz]
    decide
  have hcx : (2 * x + 1).Coprime (2 * x) := by rw [add_comm, Nat.coprime_add_self_left]; simp
  have hc : (2 * x + 1).Coprime (15 * (2 * x)) := Nat.coprime_mul_iff_right.mpr ⟨hc15, hcx⟩
  have hxp : 0 < x := by dsimp [x]; positivity
  -- Choose q so that q is 2 modulo 15 and (q - 1)/2 is divisible by x.
  obtain ⟨q, hqN, hq, hqr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * N + 2) (by positivity : 15 * (2 * x) ≠ 0) hc
  have hq15 := (hqr.of_dvd (dvd_mul_right 15 (2 * x))).trans hr
  have hq1 : Nat.ModEq (2 * x) q 1 := by
    apply (hqr.of_dvd (dvd_mul_left (2 * x) 15)).trans
    show (2 * x + 1) % (2 * x) = 1 % (2 * x)
    simp
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hq1.symm
  have heq : 2 * (x * k) + 1 = q := by rw [mul_assoc] at hk; omega
  refine ⟨x * k, by omega, ?_, by rwa [heq], by rw [heq]; exact hq15, ?_⟩
  · apply Even.mul_right
    exact ⟨2 ^ (4 * B + 2), by dsimp [x]; rw [show 4 * B + 3 = (4 * B + 2) + 1 by omega, pow_succ]; omega⟩
  · intro d hd hdB hbad
    -- An odd multiplier cannot absorb the power of two x, so x must divide d.
    let t := x * k / (2 * d)
    have hdiv := Nat.mod_add_div (x * k) (2 * d)
    rw [hbad] at hdiv
    have he : d * (2 * t + 1) = x * k := by dsimp [t]; nlinarith only [hdiv]
    have hcop : x.Coprime (2 * t + 1) := by
      apply Nat.Coprime.pow_left
      exact Nat.coprime_two_left.mpr ⟨t, rfl⟩
    have hxdiv : x ∣ d * (2 * t + 1) := he ▸ dvd_mul_right x k
    have hdlarge := Nat.le_of_dvd hd (hcop.dvd_of_dvd_mul_right hxdiv)
    have hlarge : B < x :=
      B.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B ≤ 4 * B + 3))
    omega

/-- Every finite collection of odd-multiple tests misses arbitrarily large even
exponents ruled out by unitary perfection. Here d runs through all positive
integers up to the chosen cutoff, including composite d. -/
theorem unbounded_forbidden_exponents (B N : ℕ) :
    ∃ e > N, Even e ∧ (∀ d : ℕ, 1 ≤ d → d ≤ B → e % (2 * d) ≠ d) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 ≠ e := by
  obtain ⟨e, large, evenE, prime, residue, tests⟩ := prime_witnesses B N
  refine ⟨e, large, evenE, tests, ?_⟩
  intro n perfect repeated eq
  have oddQ : Odd (2 * e + 1) := ⟨e, rfl⟩
  have factor := five_half_power (2 * e + 1) prime oddQ residue
  rw [show (2 * e + 1 - 1) / 2 = e by omega] at factor
  have forced := prime_divisor_residue perfect repeated (eq ▸ evenE) prime (by omega) (eq ▸ factor)
  omega

/-- Select a prime whose half-predecessor has exact two-adic valuation s
and whose odd part is coprime to the prescribed odd modulus r. -/
private theorem progression_prime (s r : ℕ) (ro : Odd r) :
    ∃ q v : ℕ, q.Prime ∧ q % 15 = 2 ∧ Odd v ∧ v.Coprime r ∧ q = 2 * 2 ^ s * v + 1 := by
  let x := 2 * 2 ^ s
  let m := 15 * r
  have hm : Odd m := (by decide : Odd 15).mul ro
  have hxo : Odd (x + 1) := ⟨2 ^ s, rfl⟩
  have hpow : 2 * x = 2 ^ (s + 2) := by dsimp [x]; ring
  have hc : m.Coprime (2 * x) := hpow ▸ hm.coprime_two_right.pow_right _
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder hc 2 (x + 1)
  have hxm : (x + 1).Coprime x := by rw [add_comm, Nat.coprime_add_self_left]; simp
  have hax : a.Coprime (2 * x) := hb.gcd_eq.trans <|
    Nat.coprime_mul_iff_right.mpr ⟨hxo.coprime_two_right, hxm⟩
  have ham : a.Coprime m := ha.gcd_eq.trans hm.coprime_two_left
  have hr : 0 < r := by obtain ⟨t, ht⟩ := ro; omega
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hxpos : 0 < x := by dsimp [x]; positivity
  obtain ⟨q, hqgt, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (x + 1)
    (by positivity : m * (2 * x) ≠ 0) (Nat.coprime_mul_iff_right.mpr ⟨ham, hax⟩)
  have hqm := (hqa.of_dvd (dvd_mul_right m (2 * x))).trans ha
  have hqx := (hqa.of_dvd (dvd_mul_left (2 * x) m)).trans hb
  obtain ⟨k, hd⟩ := (Nat.modEq_iff_dvd' hqgt.le).mp hqx.symm
  have hqeq : q = x * (2 * k + 1) + 1 := by
    rw [show x * (2 * k + 1) = 2 * x * k + x by ring]
    omega
  have hqr := hqm.of_dvd (show r ∣ m from dvd_mul_left _ _)
  rw [hqeq] at hqr
  have hprod : (2 * k + 1) * x ≡ 1 [MOD r] := by
    rw [mul_comm]
    exact Nat.ModEq.add_right_cancel' 1 hqr
  exact ⟨q, 2 * k + 1, hq, hqm.of_dvd (show 15 ∣ m from dvd_mul_right _ _),
    ⟨k, rfl⟩, Nat.coprime_of_mul_modEq_one x hprod, hqeq⟩

/-- Every residue class with an even representative contains an arithmetic progression
of positive even exponents excluded by a single prime divisor of 5^e + 1. -/
theorem forbidden_subprogression (a m : ℕ) (ha : Even a) (hm : 0 < m) :
    ∃ b l q : ℕ, a < b ∧ 0 < l ∧ b ≡ a [MOD m] ∧ m ∣ l ∧
      q.Prime ∧ q % 3 = 2 ∧ ∀ k : ℕ, Even (b + k * l) ∧
        q ∣ 5 ^ (b + k * l) + 1 ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
          (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
            n.factorization 5 ≠ b + k * l := by
  let A := a + 2 * m
  have hA : 0 < A := by dsimp [A]; omega
  have evenA : Even A := ha.add (even_two.mul_right m)
  obtain ⟨s, u, oddU, hAu⟩ := Nat.exists_eq_two_pow_mul_odd hA.ne'
  obtain ⟨t, r, oddR, hmr⟩ := Nat.exists_eq_two_pow_mul_odd (by positivity : 2 * m ≠ 0)
  obtain ⟨q, v, prime, residue, oddV, copR, hq⟩ := progression_prime s r oddR
  have cop : v.Coprime (2 * m) := by
    rw [hmr]
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_two_right.mpr oddV).pow_right t, copR⟩
  -- Use an odd multiple of v that preserves every residue modulo m.
  obtain ⟨w, hwv, hwm⟩ := Nat.chineseRemainder cop 0 1
  have oddW : Odd w := by
    apply Nat.odd_iff.mpr
    exact hwm.of_dvd (dvd_mul_right 2 m)
  obtain ⟨h, hwh⟩ := Nat.modEq_zero_iff_dvd.mp hwv
  have oddH : Odd h := Nat.Odd.of_mul_right (hwh ▸ oddW)
  let b := A * w
  have hwpos : 0 < w := by obtain ⟨j, hj⟩ := oddW; omega
  have hab : a < b := calc
    a < A := by dsimp [A]; omega
    _ ≤ b := Nat.le_mul_of_pos_right A hwpos
  have hb : 0 < b := by omega
  have bmod : b ≡ a [MOD m] := by
    have hw1 := hwm.of_dvd (dvd_mul_left m 2)
    have hAmod : A ≡ a [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_left m 2)
    exact (by simpa only [mul_one, b] using hw1.mul_left A : b ≡ A [MOD m]).trans hAmod
  have qform : q = 2 * (2 ^ s * v) + 1 := by rw [hq]; ring
  have oddQ : Odd q := ⟨2 ^ s * v, qform⟩
  have qr : q % 3 = 2 := by omega
  have base := five_half_power q prime oddQ residue
  rw [show (q - 1) / 2 = 2 ^ s * v by omega] at base
  refine ⟨b, m * (2 * b), q, hab, by positivity, bmod, dvd_mul_right _ _, prime, qr, ?_⟩
  intro k
  have shape : b + k * (m * (2 * b)) = b * (2 * (k * m) + 1) := by ring
  have evenE : Even (b + k * (m * (2 * b))) := shape ▸ (evenA.mul_right w).mul_right _
  have powerShape : b + k * (m * (2 * b)) =
      (2 ^ s * v) * (u * h * (2 * (k * m) + 1)) := by
    rw [shape]; dsimp only [b]; rw [hAu, hwh]; ring
  have oddK : Odd (2 * (k * m) + 1) := ⟨k * m, rfl⟩
  have factor : q ∣ 5 ^ (b + k * (m * (2 * b))) + 1 := by
    rw [powerShape, pow_mul]
    exact base.trans (by simpa only [one_pow] using
      Odd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ s * v)) 1 ((oddU.mul oddH).mul oddK))
  refine ⟨evenE, factor, ?_⟩
  intro n perfect repeated he
  have := prime_divisor_residue perfect repeated (he ▸ evenE) prime (by omega) (he ▸ factor)
  omega

/-- Arbitrarily far out, a whole block of consecutive even forbidden exponents
repeats on a common positive period. -/
theorem forbidden_even_runs (h N : ℕ) :
    ∃ a m : ℕ, N < a ∧ Even a ∧ Even m ∧ 0 < m ∧
      ∀ k i : ℕ, i < h → ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
          n.factorization 5 ≠ a + k * m + 2 * i := by
  induction h with
  | zero => exact ⟨2 * (N + 1), 2, by omega, even_two_mul _, by decide, by decide, by omega⟩
  | succ h ih =>
    obtain ⟨a, m, ha, evenA, evenM, hm, old⟩ := ih
    -- Refine at the right endpoint of each block. The earlier offsets survive
    -- because the new period is a multiple of the old one.
    obtain ⟨b, l, _, hb, hl, hbm, ⟨u, hu⟩, _, _, atEnd⟩ :=
      forbidden_subprogression (a + 2 * h) m (evenA.add (even_two_mul _)) hm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hb.le).mp hbm.symm
    refine ⟨a + t * m, l, by omega, evenA.add (evenM.mul_left t), hu ▸ evenM.mul_right u, hl, ?_⟩
    intro k i hi
    by_cases heq : i = h
    · subst i
      rw [show a + t * m + k * l + 2 * h = b + k * l by rw [ht]; ring]
      exact (atEnd k).2.2
    · rw [show a + t * m + k * l + 2 * i = a + (t + k * u) * m + 2 * i by rw [hu]; ring]
      exact old (t + k * u) i (by omega)

/-- For instance, all odd multiples of 5366 are forbidden. The prime certificate
is 10733, which divides 5^5366 + 1 and is 2 modulo 3. -/
theorem excludes_odd_multiples_5366 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    n.factorization 5 % 10732 ≠ 5366 := by
  intro bad
  let k := n.factorization 5 / 10732
  have hd := Nat.mod_add_div (n.factorization 5) 10732
  rw [bad] at hd
  have eform : n.factorization 5 = 5366 * (2 * k + 1) := by dsimp [k]; omega
  have evenE : Even (n.factorization 5) := by rw [Nat.even_iff, eform]; omega
  have baseFactor : 10733 ∣ 5 ^ 5366 + 1 := by decide +kernel
  have oddK : Odd (2 * k + 1) := ⟨k, rfl⟩
  have powerFactor := Odd.nat_add_dvd_pow_add_pow (5 ^ 5366) 1 oddK
  have fullFactor : 10733 ∣ 5 ^ n.factorization 5 + 1 := by
    rw [eform, pow_mul]
    exact baseFactor.trans (by simpa only [one_pow] using powerFactor)
  have := prime_divisor_residue perfect repeated evenE (by norm_num : Nat.Prime 10733)
    (by decide) fullFactor
  norm_num at this

end Erdos1052.EvenFive
