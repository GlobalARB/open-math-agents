import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
# Simultaneous prime-power divisors of shifted exponential sequences

Given finitely many pairs (base, offset), every positive-step progression of
exponent starts contains a subprogression on which each shifted power plus one
has a fixed, distinct, arbitrarily large prime divisor to any prescribed order.
The unitary-perfect application forces arbitrarily many repeated prime factors
of a putative completion by restricting the exponent of a single prime.
The underlying component product is from the merged Erdős 1052 reduction R1.
-/

namespace Erdos1052.PowerPatterns

/-- For any multiplicity and cutoff, some odd index multiplier coprime to r has a prime-power witness. -/
private theorem power_witness (b s r B k : ℕ) (hb : 1 < b) (hr : Odd r) :
    ∃ q v : ℕ, B < q ∧ q.Prime ∧ Odd q ∧ Odd v ∧ v.Coprime r ∧
      q ^ k ∣ b ^ (2 ^ s * v) + 1 := by
  let A := b ^ (2 ^ s)
  let K := B + r + 2
  let T := (A + 1) * K
  let u := 2 * T.factorial + 1
  have hA : 1 < A := one_lt_pow₀ hb (by positivity)
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hT : K ≤ T := by dsimp [T]; nlinarith
  have hu : 1 < u := by have := Nat.factorial_pos T; dsimp [u]; omega
  have huodd : Odd u := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := huodd.nat_add_dvd_pow_add_pow A 1
  simp only [one_pow] at hc
  have hAgrow : A < A ^ u := by
    simpa using (Nat.pow_lt_pow_right hA hu : A ^ 1 < A ^ u)
  have hc1 : c ≠ 1 := by rintro rfl; simp at hc; omega
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
  have hqbig : K < q := by
    by_contra! hsmall
    have hfull : (A + 1) * q ∣ A ^ u + 1 := hc ▸ Nat.mul_dvd_mul_left _ hqc
    have hqdiv : q ∣ A ^ u + 1 := (dvd_mul_left _ _).trans hfull
    have hqA : ¬ q ∣ A := by
      intro h
      have hpower : q ∣ A ^ u := h.trans (dvd_pow_self _ (by omega))
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right hpower).mpr hqdiv)
    have hcop : A.Coprime ((A + 1) * q) := Nat.coprime_mul_iff_right.mpr
      ⟨by simp, (hq.coprime_iff_not_dvd.mpr hqA).symm⟩
    have hbound : ((A + 1) * q).totient ≤ T :=
      (Nat.totient_le _).trans (Nat.mul_le_mul_left _ hsmall)
    obtain ⟨z, hz⟩ := Nat.dvd_factorial
      (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hq.pos)) hbound
    have hpow : A ^ (2 * T.factorial) ≡ 1 [MOD (A + 1) * q] := by
      rw [hz, show 2 * (((A + 1) * q).totient * z) = ((A + 1) * q).totient * (2 * z) by ring,
        pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop).pow (2 * z)
    have hcong : A ^ u + 1 ≡ A + 1 [MOD (A + 1) * q] := by
      simpa only [u, pow_succ, one_mul] using (hpow.mul_right A).add_right 1
    have hbad : (A + 1) * q ∣ A + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans <| Nat.modEq_zero_iff_dvd.mpr hfull)
    have := Nat.le_of_dvd (by omega : 0 < A + 1) hbad
    have := hq.two_le
    nlinarith
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrpos := hr.pos
  have hrle : r ≤ T := by dsimp [K] at hT; omega
  have hrD : r ∣ 2 * T.factorial := (Nat.dvd_factorial hrpos hrle).trans (dvd_mul_left _ _)
  have hur : u.Coprime r := by
    have hres : u ≡ 1 [MOD r] := by
      simpa [u] using (Nat.modEq_zero_iff_dvd.mpr hrD).add_right 1
    simpa using hres.gcd_eq
  have hqr : q.Coprime r := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hrpos (by dsimp [K] at hqbig; omega))
  have hd : q ∣ A ^ u + 1 := hqc.trans (hc ▸ dvd_mul_left _ _)
  have hnd : ¬ q ∣ A ^ u := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  let : Fact q.Prime := ⟨hq⟩
  have hqKodd : Odd (q ^ (k - 1)) := hqodd.pow
  have hval := padicValNat.pow_add_pow (p := q) (x := A ^ u) (y := 1)
    hqodd hd hnd hqKodd
  simp only [one_pow, padicValNat.prime_pow] at hval
  have hval1 := one_le_padicValNat_of_dvd (by positivity : A ^ u + 1 ≠ 0) hd
  have hsq : q ^ k ∣ (A ^ u) ^ (q ^ (k - 1)) + 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (by omega : q ≠ 1) (by positivity)).mpr (by omega)
  exact ⟨q, u * q ^ (k - 1), by dsimp [K] at hqbig; omega, hq, hqodd, huodd.mul hqKodd,
    Nat.coprime_mul_iff_left.mpr ⟨hur, hqr.pow_left _⟩, by simpa only [A, pow_mul] using hsq⟩

private theorem refine_power (a m x c B K : ℕ) (hm : 0 < m) (hx : 1 < x) :
    ∃ t u q : ℕ, 0 < t ∧ 0 < u ∧ B < q ∧ q.Prime ∧
      ∀ k : ℕ, q ^ K ∣ x ^ (a + (t + k * u) * m + c) + 1 := by
  let E := a + c + m
  have he : 0 < E := by dsimp [E]; omega
  obtain ⟨s, z, oddZ, hz⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  obtain ⟨j, r, oddR, hr⟩ := Nat.exists_eq_two_pow_mul_odd (by positivity : 2 * m ≠ 0)
  obtain ⟨q, v, hq, prime, _, oddV, copR, factor⟩ := power_witness x s r B K hx oddR
  have cop : v.Coprime (2 * m) := hr ▸ Nat.coprime_mul_iff_right.mpr
    ⟨oddV.coprime_two_right.pow_right j, copR⟩
  obtain ⟨w, hwv, hwm⟩ := Nat.chineseRemainder cop 0 1
  have oddW : Odd w := Nat.odd_iff.mpr (hwm.of_dvd (dvd_mul_right 2 m))
  obtain ⟨h, hwh⟩ := Nat.modEq_zero_iff_dvd.mp hwv
  have oddH : Odd h := Nat.Odd.of_mul_right (hwh ▸ oddW)
  have hwpos : 0 < w := by obtain ⟨i, hi⟩ := oddW; omega
  let b := E * w
  have hEb : E ≤ b := Nat.le_mul_of_pos_right E hwpos
  have hbase : a + c < b := by dsimp [E] at hEb; omega
  have hbmod : b ≡ a + c [MOD m] := by
    have hw := (hwm.of_dvd (dvd_mul_left m 2)).mul_left E
    have hEmod : E ≡ a + c [MOD m] := Nat.add_modEq_left_iff.mpr dvd_rfl
    exact (by simpa only [b, mul_one] using hw : b ≡ E [MOD m]).trans hEmod
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hbase.le).mp hbmod.symm
  have htpos : 0 < t := by by_contra! h; simp [show t = 0 by omega] at ht; omega
  have hb : 0 < b := by omega
  refine ⟨t, 2 * b, q, htpos, by positivity, hq, prime, ?_⟩
  intro k
  have eqn : a + (t + k * (2 * b)) * m + c =
      (2 ^ s * v) * (z * h * (2 * (k * m) + 1)) := calc
    _ = b * (2 * (k * m) + 1) := by rw [ht]; ring
    _ = _ := by dsimp only [b]; rw [hz, hwh]; ring
  have oddK : Odd (2 * (k * m) + 1) := ⟨k * m, rfl⟩
  rw [eqn, pow_mul]
  exact factor.trans (by simpa only [one_pow] using
    Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ s * v)) 1 ((oddZ.mul oddH).mul oddK))

/-- Ordered certificates for the list of (base, offset) pairs. Every prime is
larger than the previous prime and certifies every term of the same progression. -/
def CertifiedPattern (b l K : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | B, (x, c) :: xs => ∃ q > B, q.Prime ∧
      (∀ k : ℕ, q ^ K ∣ x ^ (b + k * l + c) + 1) ∧ CertifiedPattern b l K q xs

/-- Within every progression of exponent starts, all prescribed offsets and
bases simultaneously have arbitrarily high prime-power divisors. -/
theorem recurring_power_pattern (xs : List (ℕ × ℕ)) (a m B K : ℕ) (hm : 0 < m)
    (bases : ∀ z ∈ xs, 1 < z.1) :
    ∃ t u : ℕ, 0 < t ∧ 0 < u ∧ CertifiedPattern (a + t * m) (u * m) K B xs := by
  induction xs generalizing a m B with
  | nil => exact ⟨1, 1, by decide, by decide, trivial⟩
  | cons z xs ih =>
    obtain ⟨x, c⟩ := z
    obtain ⟨i, j, q, hi, hj, hq, prime, first⟩ :=
      refine_power a m x c B K hm (bases (x, c) (by simp))
    obtain ⟨t, u, ht, hu, rest⟩ := ih (a + i * m) (j * m) q
      (Nat.mul_pos hj hm) (fun z hz => bases z (by simp [hz]))
    refine ⟨i + t * j, u * j, by omega, Nat.mul_pos hu hj, q, hq, prime, ?_, ?_⟩
    · intro k
      convert first (t + k * u) using 2
      ring
    · convert rest using 1 <;> ring
private theorem extract_repeated {p b l K B h : ℕ}
    (hc : CertifiedPattern b l K B (List.replicate h (p, 0))) :
    ∃ S : Finset ℕ, S.card = h ∧ ∀ q ∈ S, B < q ∧ q.Prime ∧ ∀ k : ℕ, q ^ K ∣ p ^ (b + k * l) + 1 := by
  induction h generalizing B with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ h ih =>
    rw [List.replicate_succ] at hc
    obtain ⟨q, hB, prime, head, tail⟩ := hc
    obtain ⟨S, card, props⟩ := ih tail
    have hq : q ∉ S := fun hs => (lt_irrefl q) (props q hs).1
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hq, card], ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hs
    · exact ⟨hB, prime, by simpa using head⟩
    · exact ⟨hB.trans (props z hs).1, (props z hs).2⟩

/-- In every exponent progression one can force as many distinct large primes
as desired, each to a prescribed multiplicity in every possible unitary perfect
completion. The chosen primes work simultaneously along one subprogression. -/
theorem forced_prime_powers (p a m B K count : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ t u : ℕ, 0 < t ∧ 0 < u ∧ ∃ S : Finset ℕ, S.card = count ∧
      ∀ q ∈ S, B < q ∧ q.Prime ∧ ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n →
        n.factorization p = a + t * m + k * (u * m) → q ^ K ∣ n := by
  obtain ⟨t, u, ht, hu, hc⟩ := recurring_power_pattern
    (List.replicate count (p, 0)) a m (max B 2) K hm (by
      intro z hz
      have : z = (p, 0) := List.eq_of_mem_replicate hz
      simpa [this] using hp.one_lt)
  obtain ⟨S, card, hall⟩ := extract_repeated hc
  refine ⟨t, u, ht, hu, S, card, ?_⟩
  intro q hq
  obtain ⟨hB, prime, powers⟩ := hall q hq
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hB, prime, ?_⟩
  intro k n perfect he
  have hexp : 0 < n.factorization p := by rw [he]; positivity
  have hpN : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (hp.dvd_iff_one_le_factorization perfect.2.ne').mpr hexp, perfect.2.ne'⟩
  have hfactor := Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hpN
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect, add_comm 1, he] at hfactor
  have oddQ : Odd q := prime.odd_of_ne_two (by omega)
  exact (oddQ.coprime_two_right.pow_left K).dvd_of_dvd_mul_left ((powers k).trans hfactor)

end Erdos1052.PowerPatterns
