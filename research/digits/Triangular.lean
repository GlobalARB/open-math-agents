import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Prescribed decimal digit sums of triangular numbers

For d ≥ 2 the congruence obstruction modulo nine is the only obstruction to
occurring infinitely often. The construction separates decimal blocks at
two scales. First set x = 10^t − b, which makes s(x) + s(2x²) grow by 18 for
each additional digit. Then T(2x · 10^k) has this same sum for arbitrarily
large k. Eight base cases give all admissible residues modulo 18.
-/

namespace TriangularDigits

def digitSum (n : ℕ) := (Nat.digits 10 n).sum
def triangular (n : ℕ) := n*(n+1)/2

private theorem split {k l : ℕ} (h : l < 10^k) (a : ℕ) :
    digitSum (l+10^k*a) = digitSum l + digitSum a := by
  by_cases ha : a = 0
  · simp [ha,digitSum]
  have hn := (Nat.digits_length_le_iff (b:=10) (by decide) l).mpr h
  have he := Nat.digits_append_zeroes_append_digits (b:=10) (n:=l)
      (k:=k-(Nat.digits 10 l).length) (m:=a) (by decide) (by omega)
  rw [Nat.add_sub_of_le hn] at he
  simp [digitSum,← he]

private theorem complement_step (t b : ℕ) (hb : 0 < b) (hle : b ≤ 10^t) :
    digitSum (10^(t+1)-b) = digitSum (10^t-b) + 9 := by
  have hlt : 10^t-b < 10^t := by omega
  rw [show 10^(t+1)-b = (10^t-b)+10^t*9 by rw [pow_succ]; omega, split hlt]
  rfl

private theorem square_split (t b : ℕ) (hb : 0 < b) (hmid : 4*b ≤ 10^t)
    (hlo : 2*b^2 < 10^t) :
    digitSum (2*(10^t-b)^2) = digitSum (2*b^2) + digitSum (10^t-4*b) + 1 := by
  have hm : 10^t-4*b < 10^t := by omega
  have he : 2*(10^t-b)^2 = 2*b^2 + 10^t*((10^t-4*b)+10^t*1) := by
    zify [show b ≤ 10^t by omega,hmid]
    ring
  rw [he, split hlo, split hm, add_assoc]
  rfl

private def weight (x : ℕ) := digitSum x + digitSum (2*x^2)

private theorem progression (b t j : ℕ) (hb : 0 < b)
    (hmid : 4*b ≤ 10^t) (hlo : 2*b^2 < 10^t) :
    weight (10^(t+j)-b) = weight (10^t-b) + 18*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 10^t ≤ (10:ℕ)^(t+j) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsucc : 10^(t+j) ≤ (10:ℕ)^(t+j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h : weight (10^(t+j+1)-b) = weight (10^(t+j)-b) + 18 := by
      unfold weight
      rw [square_split _ b hb (by omega) (by omega),square_split _ b hb (by omega) (by omega),
        complement_step _ b hb (by omega), complement_step _ (4*b) (by omega) (by omega)]
      omega
    rw [Nat.add_succ, h, ih]
    omega

/-- A separated decimal block gives triangular numbers of arbitrary size and fixed digit sum. -/
private theorem realize (x : ℕ) (hx : 0 < x) (N : ℕ) :
    ∃ n, N < triangular n ∧ digitSum (triangular n) = weight x := by
  let k := max N x + 1
  let B := (10:ℕ)^k
  have hbig : max N x < B := by
    have := Nat.lt_pow_self (a:=10) (n:=k) (by decide)
    dsimp only [k,B] at *
    omega
  have hN := le_max_left N x
  have hX := le_max_right N x
  refine ⟨2*x*B,?_⟩
  have ht : triangular (2*x*B) = 0+B*(x+B*(2*x^2)) := by
    unfold triangular
    apply Nat.div_eq_of_eq_mul_right (by decide)
    ring
  rw [ht]
  constructor
  · have hB : 0 < B := by omega
    nlinarith [Nat.le_mul_of_pos_right B hx, Nat.zero_le (B*(B*(2*x^2)))]
  · change digitSum (0+10^k*(x+10^k*(2*x^2))) = _
    rw [split (by positivity), split (show x < 10^k by omega)]
    simp [digitSum,weight]


private def attainable (d : ℕ) := ∀ N : ℕ, ∃ n, N < triangular n ∧ digitSum (triangular n) = d

private theorem generic (b t d : ℕ) (hb : 0 < b) (hmid : 4*b ≤ 10^t)
    (hlo : 2*b^2 < 10^t) (hbase : weight (10^t-b) = d) (j : ℕ) :
    attainable (d+18*j) := by
  have hpow : 10^t ≤ (10:ℕ)^(t+j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 0 < 10^(t+j)-b := by omega
  rw [← hbase, ← progression b t j hb hmid hlo]
  exact realize _ hx

private theorem six : attainable 6 := by
  intro N
  let k := N+1
  let B := (10:ℕ)^k
  have hn : N < B := by
    have h : k < 10^k := Nat.lt_pow_self (by decide)
    dsimp [k,B] at *
    omega
  have hb : 3 < B := by
    have := Nat.pow_le_pow_right (n:=10) (by decide) (show 1 ≤ k by dsimp [k]; omega)
    dsimp [B]
    omega
  refine ⟨2*B+1,?_⟩
  have ht : triangular (2*B+1) = 1+B*(3+B*2) := by
    unfold triangular
    apply Nat.div_eq_of_eq_mul_right (by decide)
    ring
  rw [ht]
  refine ⟨by nlinarith,?_⟩
  change digitSum (1+10^k*(3+10^k*2)) = 6
  rw [split (show 1 < 10^k by omega), split (show 3 < 10^k by omega)]
  decide

/-- Every admissible decimal digit sum greater than one occurs on arbitrarily
large triangular numbers, including targets which are themselves nontriangular. -/
theorem all_residues (d : ℕ) (hd : 2 ≤ d)
    (h : d%9 = 0 ∨ d%9 = 1 ∨ d%9 = 3 ∨ d%9 = 6) :
    ∀ N : ℕ, ∃ n, N < triangular n ∧ digitSum (triangular n) = d := by
  change attainable d
  by_cases h3 : d = 3
  · subst d
    exact (show weight 1 = 3 by decide) ▸ realize 1 (by decide)
  by_cases h6 : d = 6
  · subst d
    exact six
  by_cases h9 : d = 9
  · subst d
    exact (show weight 4 = 9 by decide) ▸ realize 4 (by decide)
  by_cases h10 : d = 10
  · subst d
    exact (show weight 2 = 10 by decide) ▸ realize 2 (by decide)
  by_cases h12 : d = 12
  · subst d
    exact (show weight 3 = 12 by decide) ▸ realize 3 (by decide)
  by_cases h15 : d = 15
  · subst d
    exact (show weight 6 = 15 by decide) ▸ realize 6 (by decide)
  by_cases h21 : d = 21
  · subst d
    exact (show weight 12 = 21 by decide) ▸ realize 12 (by decide)
  by_cases h24 : d = 24
  · subst d
    exact (show weight 7 = 24 by decide) ▸ realize 7 (by decide)
  by_cases h27 : d = 27
  · subst d
    exact (show weight 18 = 27 by decide) ▸ realize 18 (by decide)
  by_cases h30 : d = 30
  · subst d
    exact (show weight 28 = 30 by decide) ▸ realize 28 (by decide)
  by_cases hr0 : d%18 = 0
  · have eq : d = 18 + 18*((d-18)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 1 1 18 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr1 : d%18 = 1
  · have eq : d = 19 + 18*((d-19)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 2 1 19 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr3 : d%18 = 3
  · have eq : d = 39 + 18*((d-39)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 7 2 39 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr6 : d%18 = 6
  · have eq : d = 42 + 18*((d-42)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 3 2 42 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr9 : d%18 = 9
  · have eq : d = 45 + 18*((d-45)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 15 3 45 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr10 : d%18 = 10
  · have eq : d = 28 + 18*((d-28)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 5 2 28 (by decide) (by decide) (by decide) (by decide) _
  by_cases hr12 : d%18 = 12
  · have eq : d = 48 + 18*((d-48)/18) := by omega
    conv => arg 1; rw [eq]
    exact generic 9 3 48 (by decide) (by decide) (by decide) (by decide) _
  have eq : d = 33 + 18*((d-33)/18) := by omega
  conv => arg 1; rw [eq]
  exact generic 4 2 33 (by decide) (by decide) (by decide) (by decide) _


private theorem residue_of_triangular (n : ℕ) :
    let r := digitSum (triangular n) % 9
    r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 6 := by
  have hd : triangular n % 9 = digitSum (triangular n) % 9 :=
    Nat.modEq_nine_digits_sum _
  have hmul : triangular n * 2 = n*(n+1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have hprod : (triangular n * 2) % 9 = ((n%9)*((n%9+1)%9))%9 := by
    rw [hmul,Nat.mul_mod n (n+1),Nat.add_mod n 1]
  have htable : ∀ i : Fin 9, (i.val*((i.val+1)%9))%9 = 0 ∨
      (i.val*((i.val+1)%9))%9 = 2 ∨ (i.val*((i.val+1)%9))%9 = 6 ∨
      (i.val*((i.val+1)%9))%9 = 3 := by decide
  have ht := htable ⟨n%9, Nat.mod_lt _ (by decide)⟩
  dsimp only at ht ⊢
  omega

/-- Complete classification for prescribed sums d ≥ 2. -/
theorem prescribed_digits_iff (d : ℕ) (hd : 2 ≤ d) :
    (∀ N : ℕ, ∃ n, N < triangular n ∧ digitSum (triangular n) = d) ↔
      d%9 = 0 ∨ d%9 = 1 ∨ d%9 = 3 ∨ d%9 = 6 := by
  refine ⟨?_, all_residues d hd⟩
  intro h
  obtain ⟨n,_,rfl⟩ := h 0
  exact residue_of_triangular n

#print axioms prescribed_digits_iff
end TriangularDigits
