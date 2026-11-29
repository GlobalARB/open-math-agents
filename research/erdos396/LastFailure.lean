import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.ByContra

/-! A unique non-governor has local numerical deficit at most one at every prime.
The uniqueness of the failing prime is a separate, false assertion. -/
namespace Erdos396Scanner
open Finset

private theorem mulval {x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization p = x.factorization p + y.factorization p := by
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply]

private theorem divval {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ∣ y) (p : ℕ) :
    x.factorization p ≤ y.factorization p := (Nat.factorization_le_iff_dvd hx hy).mpr h p

theorem central_factorial_bound (i p : ℕ) (hp : p.Prime) :
    i.centralBinom.factorization p ≤ i.factorial.factorization p + 1 := by
  let t := i/p
  have hsmall : i < p*(t+1) := by
    dsimp [t]
    rw [Nat.mul_succ]
    have := Nat.mod_lt i hp.pos
    have := Nat.div_add_mod i p
    omega
  have hexp : ∀ s : ℕ, 2*(s+1) ≤ p^(s+1) := by
    intro s
    induction s with
    | zero => simpa using hp.two_le
    | succ s ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (p^(s+1)) hp.two_le
      omega
  have hlog : Nat.log p (2*i) < t+2 := by
    apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero (t+1))
    calc
      _ < 2*(p*(t+1)) := Nat.mul_lt_mul_of_pos_left hsmall (by decide)
      _ = (2*(t+1))*p := by ac_rfl
      _ ≤ p^(t+1)*p := Nat.mul_le_mul_right _ (hexp t)
      _ = _ := (pow_succ p (t+1)).symm
  have hfac := divval (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    (Nat.factorial_dvd_factorial (Nat.mul_div_le i p)) p
  rw [Nat.factorization_factorial_mul hp] at hfac
  have hbin : i.centralBinom.factorization p ≤ Nat.log p (2*i) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  dsimp [t] at hlog
  omega

private theorem two_formula (n : ℕ) :
    n.centralBinom.factorization 2 + n.factorial.factorization 2 = n := by
  have h := congrArg (fun x : ℕ => x.factorization 2) (Nat.add_choose_mul_factorial_mul_factorial n n)
  change (((n+n).choose n * n.factorial) * n.factorial).factorization 2 =
    (n+n).factorial.factorization 2 at h
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
    mulval (Nat.mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    mulval (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_factorial_mul Nat.prime_two] at h
  omega

theorem two_subadd (m i : ℕ) : (m+i).centralBinom.factorization 2 ≤
    m.centralBinom.factorization 2 + i.centralBinom.factorization 2 := by
  have h := divval (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _) (Nat.factorial_mul_factorial_dvd_factorial_add m i) 2
  rw [mulval (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
  have := two_formula m
  have := two_formula i
  have := two_formula (m+i)
  omega

private theorem shifted_val {m p e : ℕ} (hp : p.Prime) (hd : p^e ∣ m)
    (a : ℕ) (ha : 0 < a) (hl : a < p^e) :
    (m+a).factorization p = a.factorization p := by
  have hm : m+a ≠ 0 := by omega
  have hnd : ¬ p^e ∣ a := fun h => (Nat.not_le_of_gt hl) (Nat.le_of_dvd ha h)
  have hsmall : a.factorization p < e := by
    by_contra! h
    exact hnd ((hp.pow_dvd_iff_le_factorization ha.ne').mpr h)
  have hsum : (m+a).factorization p < e := by
    by_contra! h
    exact hnd ((Nat.dvd_add_iff_right hd).mpr ((hp.pow_dvd_iff_le_factorization hm).mpr h))
  apply Nat.le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization ha.ne').mp
    apply (Nat.dvd_add_iff_right ((pow_dvd_pow _ hsum.le).trans hd)).mpr
    exact (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
  · apply (hp.pow_dvd_iff_le_factorization hm).mp
    apply dvd_add ((pow_dvd_pow _ hsmall.le).trans hd)
    exact (hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl

private theorem rec_val (p s : ℕ) : (s+1).factorization p + (s+1).centralBinom.factorization p =
    (2:ℕ).factorization p + (2*s+1).factorization p + s.centralBinom.factorization p := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ s)
  change ((s+1) * (s+1).centralBinom).factorization p =
    (2*(2*s+1) * s.centralBinom).factorization p at h
  rwa [mulval (by omega : s+1 ≠ 0) (Nat.centralBinom_ne_zero _),
    mulval (by omega : 2*(2*s+1) ≠ 0) (Nat.centralBinom_ne_zero _),
    mulval (by decide : 2 ≠ 0) (by omega : 2*s+1 ≠ 0)] at h

theorem central_separate {p m e : ℕ} (hp : p.Prime) (hd : p^e ∣ m) :
    ∀ i : ℕ, 2*i < p^e → (m+i).centralBinom.factorization p =
      m.centralBinom.factorization p + i.centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp [Nat.centralBinom]
  | succ i ih =>
    intro hl
    have hms := rec_val p (m+i)
    have his := rec_val p i
    have hv := shifted_val hp hd (i+1) (by omega) (by omega)
    have hv' := shifted_val hp (dvd_mul_of_dvd_right hd 2) (2*i+1) (by omega) (by omega)
    rw [show m+i+1 = m+(i+1) by omega, hv,
      show 2*(m+i)+1 = 2*m+(2*i+1) by omega, hv'] at hms
    have := ih (by omega)
    omega

theorem odd_prime_power_null {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (d : ℕ) :
    (p^d).centralBinom.factorization p = 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp
    (Nat.lt_succ_self (Nat.log p (p^d+p^d))), Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_,hj⟩ := Finset.mem_filter.mp hj
  by_cases h : j ≤ d
  · rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p h))] at hj
    have := Nat.pow_pos hp.pos (n := j)
    omega
  · have ht : p^d*3 ≤ p^j := by
      calc
        _ ≤ p^d*p := Nat.mul_le_mul_left _ hodd
        _ = p^(d+1) := (pow_succ p d).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    have := Nat.pow_pos hp.pos (n := d)
    rw [Nat.mod_eq_of_lt (by omega : p^d < p^j)] at hj
    omega

/-- Whenever the valuation deficit is at least two, a strictly later term in the same
block fails the individual divisibility test at that very prime. In particular this
precludes all such deficits in blocks with exactly one non-governor. -/
theorem second_failure {m i p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hw : m*i.factorial ∣ (m+i).centralBinom)
    (hg : m.centralBinom.factorization p + 2 ≤ m.factorization p) :
    ∃ a : ℕ, m < a ∧ a ≤ m+i ∧ a.centralBinom.factorization p < a.factorization p := by
  have hv := divval (Nat.mul_ne_zero hm.ne' (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero _) hw p
  rw [mulval hm.ne' (Nat.factorial_ne_zero _)] at hv
  have hf := central_factorial_bound i p hp
  by_cases htwo : p=2
  · subst p
    have := two_subadd m i
    omega
  have hodd : 3 ≤ p := by have := hp.two_le; omega
  let d := m.factorization p - 1
  have he : m.factorization p = d+1 := by dsimp [d]; omega
  have hd : p^(d+1) ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr he.ge
  have hpow : 2*p^d < p^(d+1) := by
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left hodd (Nat.pow_pos hp.pos)
  have hi : p^d ≤ i := by
    by_contra! hh
    have hh' : 2*i < p^(d+1) := by omega
    have := central_separate hp hd i hh'
    omega
  have hshift := central_separate hp hd (p^d) hpow
  rw [odd_prime_power_null hp hodd] at hshift
  have hva := shifted_val hp hd (p^d) (Nat.pow_pos hp.pos) (by omega)
  rw [Nat.factorization_pow_self hp] at hva
  exact ⟨m+p^d, by have := Nat.pow_pos hp.pos (n := d); omega,by omega,by omega⟩

private theorem tail_dvd (n k j : ℕ) (hj : j≤k) :
    (n-j)*j.factorial ∣ n.descFactorial (k+1) := by
  induction k, hj using Nat.le_induction with
  | base =>
    rw [Nat.descFactorial_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_descFactorial n j)
  | succ k hk ih =>
    rw [Nat.descFactorial_succ]
    exact dvd_mul_of_dvd_right ih _

theorem witness_second_failure {n k j p : ℕ} (hn : k<n) (hj : j≤k)
    (hp : p.Prime) (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (hg : (n-j).centralBinom.factorization p+2 ≤ (n-j).factorization p) :
    ∃ a : ℕ, n-j<a ∧ a≤n ∧ a.centralBinom.factorization p<a.factorization p := by
  have hd := (tail_dvd n k j hj).trans hw
  have he : n-j+j=n := by omega
  have h := second_failure (m:=n-j) (i:=j) (by omega) hp (by rwa [he]) hg
  rwa [he] at h

/-- In any witness, the last non-governor has numerical deficit at most one at
every prime. This includes each witness admitted by the single-non-governor scanner. -/
theorem last_failure_has_unit_deficit {n k j p : ℕ} (hn : k<n) (hj : j≤k)
    (hp : p.Prime) (hw : n.descFactorial (k+1) ∣ n.centralBinom)
    (hlast : ∀ a : ℕ, n-j<a → a≤n → a ∣ a.centralBinom)
    (hbad : (n-j).centralBinom.factorization p < (n-j).factorization p) :
    (n-j).factorization p = (n-j).centralBinom.factorization p+1 := by
  by_contra! h
  obtain ⟨a,ha,han,hf⟩ := witness_second_failure hn hj hp hw (by omega :
    (n-j).centralBinom.factorization p+2 ≤ (n-j).factorization p)
  exact hf.not_ge (divval (by omega) (Nat.centralBinom_ne_zero _) (hlast a ha han) p)

end Erdos396Scanner
