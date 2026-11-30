import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-! Number Master Q2 (MathOverflow 449250). Two independent offers at each stage. -/
namespace NumberMaster.Pairs

/-- A zero capital is absorbing for nonnegative offers. -/
noncomputable def takePair (c x y : ℝ) : ℝ :=
  if max x y ≤ c then c + max x y else if min x y ≤ c then c + min x y else 0

/-- Expected payoff when a draw equals a with probability 1-q and b with
probability q. Either mixed pair gives the same greedy move. -/
noncomputable def value (a b q : ℝ) : ℕ → ℝ → ℝ
  | 0, c => c
  | n+1, c => (1-q)^2 * value a b q n (takePair c a a) +
      2*q*(1-q) * value a b q n (takePair c a b) + q^2 * value a b q n (takePair c b b)

private theorem dead (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    value a b q n 0 = 0 := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : takePair 0 x y = 0 := by
    unfold takePair
    split_ifs with h h
    · rw [zero_add]; exact le_antisymm h (hx.trans (le_max_left ..))
    · rw [zero_add]; exact le_antisymm h (le_min hx hy)
    · rfl
  induction n with
  | zero => rfl
  | succ n ih => simp [value, step a a ha ha, step a b ha hb, step b b hb hb, ih]

private theorem unlocked (m n : ℕ) (q c : ℝ) (hc : m+1 ≤ c) :
    value 1 (m+1) q n c = c + n*(1 + m*(2*q-q^2)) := by
  induction n generalizing c with
  | zero => simp [value]
  | succ n ih =>
    have h : (1 : ℝ) ≤ m+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    simp only [value, takePair, max_self, min_self, max_eq_right h, if_pos hc, if_pos (h.trans hc)]
    rw [ih _ (by linarith), ih _ (by linarith)]
    push_cast
    ring

private theorem locked (m k n : ℕ) (hk : k < m) (q : ℝ) :
    value 1 (m+1) q (n+1) (k+1) = (1-q^2) * value 1 (m+1) q n ((k:ℝ)+2) := by
  have h : (1 : ℝ) ≤ m+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsmall : ¬ (m:ℝ)+1 ≤ k+1 := by exact_mod_cast (show ¬ m+1 ≤ k+1 by omega)
  simp only [value, takePair, max_self, min_self, max_eq_right h, min_eq_left h,
    if_neg hsmall, if_pos (show (1 : ℝ) ≤ k+1 by linarith [Nat.cast_nonneg (α := ℝ) k]),
    dead 1 (m+1) q (by norm_num) (by positivity), mul_zero, add_zero]
  rw [show (k:ℝ)+1+1 = k+2 by ring]
  ring

private theorem before_unlock (m r k t : ℕ) (hk : k+r ≤ m) (q : ℝ) :
    value 1 (m+1) q (r+t) (k+1) =
      (1-q^2)^r * value 1 (m+1) q t ((k+r:ℕ)+1) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [show r+1+t = (r+t)+1 by omega, locked m k _ (by omega),
      show (k:ℝ)+2 = (↑(k+1 : ℕ) : ℝ)+1 by push_cast; ring, ih (k+1) (by omega),
      show k+1+r = k+(r+1) by omega, pow_succ]
    ring

/-- There are m vulnerable rounds to reach the upper offer m+1. Afterwards
both offers are affordable on every surviving path. -/
theorem exact_value (m n : ℕ) (q : ℝ) :
    value 1 (m+1) q n 1 = (1-q^2)^(min n m) *
      (1+n+(n-m : ℕ)*(m : ℝ)*(2*q-q^2)) := by
  by_cases h : m ≤ n
  · have hh := before_unlock m m 0 (n-m) (by omega) q
    simp only [zero_add, Nat.cast_zero, zero_add, Nat.add_sub_of_le h] at hh
    rw [hh, unlocked m _ _ _ (by simp), Nat.min_eq_right h]
    rw [Nat.cast_sub h]
    ring
  · have hh := before_unlock m n 0 0 (by omega) q
    simpa [Nat.min_eq_left (show n ≤ m by omega), Nat.sub_eq_zero_of_le (by omega : n ≤ m),
      value, add_comm] using hh

/-- The vulnerability penalty offsets the gain from raising the large offer. -/
private theorem risk_bound (k : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (1-q^2)^k * q * Real.sqrt k ≤ 1 := by
  let d := 1-q^2
  have hd : 0 ≤ d := by dsimp [d]; nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]
  have hd' : d ≤ 1 := by dsimp [d]; nlinarith [sq_nonneg q]
  have mass (j : ℕ) : (1+j*q^2)*d^j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ d j, Nat.cast_succ]
      calc
        _ ≤ (1+(j:ℝ)*q^2)*d^j := by
          rw [← mul_assoc, mul_right_comm _ (d^j)]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd _)
          dsimp [d]
          nlinarith [sq_nonneg (q^2), mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sq_nonneg (q^2))]
        _ ≤ 1 := ih
  have hdp := pow_nonneg hd k
  have hdp' : d^k ≤ 1 := pow_le_one₀ hd hd'
  have hs := Real.sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hb : d^k*(k*q^2) ≤ 1 := by nlinarith [mass k]
  have hh : (d^k*q*Real.sqrt k)^2 ≤ 1 := calc
    _ = d^k * (d^k*(k*q^2)) := by rw [mul_pow, hs]; ring
    _ ≤ 1*1 := mul_le_mul hdp' hb (by positivity) (by norm_num)
    _ = 1 := by norm_num
  change d^k*q*Real.sqrt k ≤ 1
  by_contra! h
  nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) h]

/-- Uniform upper bound over all two-point laws on {1,m+1}. -/
theorem upper (m n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    value 1 (m+1) q n 1 ≤ 1+n+2*n*Real.sqrt n := by
  rw [exact_value]
  have hd : 0 ≤ 1-q^2 := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]
  have hd' : 1-q^2 ≤ 1 := by nlinarith [sq_nonneg q]
  have hb : (1-q^2)^(min n m) ≤ 1 := pow_le_one₀ hd hd'
  by_cases h : m ≤ n
  · rw [Nat.min_eq_right h] at *
    rw [mul_add]
    have hbase := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 1+n)
    have hgain : (1-q^2)^m * ((n-m : ℕ)*(m : ℝ)*(2*q-q^2)) ≤
        2*(n-m : ℕ)*Real.sqrt m := calc
      _ ≤ (1-q^2)^m * ((n-m : ℕ)*(m : ℝ)*(2*q)) := by gcongr; nlinarith [sq_nonneg q]
      _ = (2*(n-m : ℕ)*Real.sqrt m)*((1-q^2)^m*q*Real.sqrt m) := by
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m) |> congrArg
          (fun v => 2*(n-m : ℕ)*(1-q^2)^m*q*v)]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (risk_bound m q hq hq') (by positivity : 0 ≤ 2*(n-m : ℕ)*Real.sqrt m)
    have hsize : (2:ℝ)*(n-m : ℕ)*Real.sqrt m ≤ 2*n*Real.sqrt n := by gcongr; omega
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ m)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hbase := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 1+n)
    linarith [show 0 ≤ 2*(n:ℝ)*Real.sqrt n by positivity]

/-- For every horizon n≥4, a concrete two-point law scores at least n√n/16. -/
theorem lower (n : ℕ) (hn : 4 ≤ n) :
    let m := n/2
    let q := 1/(2*Real.sqrt m)
    0 < q ∧ q ≤ 1 ∧ (n:ℝ)*Real.sqrt n/16 ≤ value 1 (m+1) q n 1 := by
  let m := n/2
  let r := Real.sqrt m
  let q := 1/(2*r)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hm'
  have hrpos : 0 < r := by linarith
  have hrs : r^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).2; linarith
  refine ⟨hq,hq',?_⟩
  change (n:ℝ)*Real.sqrt n/16 ≤ value 1 (m+1) q n 1
  rw [exact_value, Nat.min_eq_right hmn]
  have hqr : 2*r*q=1 := by dsimp [q]; field_simp
  have hmqq : (m:ℝ)*q^2 = 1/4 := by nlinarith [congrArg (fun z : ℝ => z^2) hqr, congrArg (fun z : ℝ => z*q^2) hrs]
  have hsurv : 3/4 ≤ (1-q^2)^m := by
    have bern := one_add_mul_le_pow (a := -(q^2)) (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]) m
    simpa only [← sub_eq_add_neg, mul_neg, hmqq] using (show 3/4 ≤ (1 + -(q^2))^m by linarith)
  have hdiff : (n:ℝ)/2 ≤ (n-m : ℕ) := by
    have : n ≤ 2*(n-m) := by dsimp [m]; omega
    have h : (n:ℝ) ≤ 2*(n-m : ℕ) := by exact_mod_cast this
    linarith
  have hs : Real.sqrt n ≤ 2*r := by
    have h : n ≤ 4*m := by dsimp [m]; omega
    have h' : (n:ℝ) ≤ 4*m := by exact_mod_cast h
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n), Real.sqrt_nonneg (n:ℝ)]
  have hmq : (m:ℝ)*q = r/2 := by nlinarith [congrArg (fun z : ℝ => z*r) hqr, congrArg (fun z : ℝ => z*q) hrs]
  have hg : q ≤ 2*q-q^2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
  have hscale : (n:ℝ)/2*(r/2) ≤ (n-m : ℕ)*(m : ℝ)*(2*q-q^2) := calc
    _ ≤ (n-m : ℕ)*((m:ℝ)*q) := by rw [hmq]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hpositive : (n:ℝ)/2*(r/2) ≤ 1+n+(n-m : ℕ)*(m : ℝ)*(2*q-q^2) := by linarith
  have prod := mul_le_mul hsurv hpositive (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- Round every offer up to a positive integer, including offers below one. -/
private noncomputable def roundedOffer (x : ℝ) : ℕ := max 1 ⌈x⌉₊

private def newCapital (k X Y : ℕ) : ℕ :=
  if Y ≤ k then k+Y else if X ≤ k then k+X else 0

private theorem step_round {x y c : ℝ} (hxy : x ≤ y) {k : ℕ} (hk : 1 ≤ k) (hc : c ≤ k) :
    takePair c x y ≤ (newCapital k (roundedOffer x) (roundedOffer y) : ℝ) := by
  have le_round (v : ℝ) : v ≤ roundedOffer v :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈v⌉₊)
  have fits (v : ℝ) (hv : v ≤ c) : roundedOffer v ≤ k :=
    max_le hk (Nat.ceil_le.mpr (hv.trans hc))
  simp only [takePair, newCapital, min_eq_left hxy, max_eq_right hxy]
  split_ifs with hy hY hX hY hx hX hx <;> push_cast <;>
    first | positivity | (exfalso; solve_by_elim) | linarith [le_round x, le_round y]

private theorem nat_step (k X Y : ℕ) (h : X ≤ Y) :
    takePair k X Y = (newCapital k X Y : ℝ) := by
  have h' : (X : ℝ) ≤ Y := by exact_mod_cast h
  simp only [takePair, newCapital, min_eq_left h', max_eq_right h', Nat.cast_le]
  split_ifs <;> push_cast <;> rfl

private theorem take_nonneg (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ takePair c x y := by
  unfold takePair
  split_ifs <;> positivity

private theorem rounding_dominates {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (n k : ℕ) (c : ℝ) (hc : 0 ≤ c) (hck : c ≤ k) :
    value a b q n c ≤ value (roundedOffer a) (roundedOffer b) q n k := by
  induction n generalizing c k with
  | zero => exact hck
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hc' : c = 0 := by simpa using le_antisymm hck (by simpa using hc)
      rw [hc', Nat.cast_zero, dead a b q ha (ha.trans hab), dead _ _ _ (by positivity) (by positivity)]
    · have one (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
          value a b q n (takePair c x y) ≤ value (roundedOffer a) (roundedOffer b) q n
            (takePair k (roundedOffer x) (roundedOffer y)) := by
        have hr : roundedOffer x ≤ roundedOffer y := max_le_max_left 1 (Nat.ceil_mono hxy)
        rw [nat_step _ _ _ hr]
        exact ih _ _ (take_nonneg _ _ _ hc hx (hx.trans hxy)) (step_round hxy hk hck)
      simp only [value]
      have hmix : 0 ≤ 2*q*(1-q) := by positivity [sub_nonneg.mpr hq']
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (one a a ha le_rfl) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (one a b ha hab) hmix))
        (mul_le_mul_of_nonneg_left (one b b (ha.trans hab) le_rfl) (sq_nonneg _))

/-- For any nonnegative two-point law, the expected score is O(n sqrt n),
uniformly in both offer values and their probabilities. -/
theorem two_point_upper {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n : ℕ) : value a b q n 1 ≤ 1+n+2*n*Real.sqrt n := by
  by_cases small : a ≤ 1
  · have hone : roundedOffer a = 1 := max_eq_left (Nat.ceil_le.mpr (by simpa using small))
    have bound := rounding_dominates ha hab hq hq' n 1 1 (by norm_num) (by norm_num)
    let m := roundedOffer b - 1
    have hmb : (roundedOffer b : ℝ) = (m : ℝ)+1 := by
      have hpos : 1 ≤ roundedOffer b := le_max_left ..
      exact_mod_cast (show roundedOffer b = m+1 by dsimp only [m]; omega)
    simp only [hone, Nat.cast_one, hmb] at bound
    exact bound.trans (upper m n hq hq')
  · cases n with
    | zero => simp [value]
    | succ n =>
      have h (x y : ℝ) (hx : 1 < x) (hy : 1 < y) : takePair 1 x y = 0 := by
        simp [takePair, not_le.mpr (lt_min hx hy), not_le.mpr (hx.trans_le (le_max_left ..))]
      have ha' := lt_of_not_ge small
      simp only [value, h a a ha' ha', h a b ha' (ha'.trans_le hab), h b b (ha'.trans_le hab)
        (ha'.trans_le hab), dead a b q ha (ha.trans hab), mul_zero, zero_add]
      positivity

/-- These two bounds concern the same optimization over two-value laws.
The witness uses the offers 1 and floor(n/2)+1. -/
theorem two_point_growth (n : ℕ) (hn : 4 ≤ n) :
    (∀ a b q : ℝ, 0 ≤ a → a ≤ b → 0 ≤ q → q ≤ 1 →
      value a b q n 1 ≤ 1+n+2*n*Real.sqrt n) ∧
    (∃ b q : ℝ, 1 ≤ b ∧ 0 < q ∧ q ≤ 1 ∧
      (n:ℝ)*Real.sqrt n/16 ≤ value 1 b q n 1) := by
  refine ⟨fun _ _ _ ha hab hq hq' => two_point_upper ha hab hq hq' n, ?_⟩
  obtain ⟨hq,hq',hval⟩ := lower n hn
  exact ⟨(↑(n/2 : ℕ) : ℝ)+1, _, by linarith [Nat.cast_nonneg (α := ℝ) (n/2)], hq,hq',hval⟩

#print axioms two_point_growth
#print axioms two_point_upper
#print axioms lower
end NumberMaster.Pairs
