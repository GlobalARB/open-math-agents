import research.games.TwoBaskets

/-!
# A legal strategy that benefits from deciding after play

Use a block of central coins until time t. Pick the basket that has appeared more
often. After that, give it the largest remaining coin whenever it appears and
give the other basket the smallest remaining coin. The indices of each kind of
draw are ranked chronologically. This implements the policy using only the
observed bits and proves each coin is used once.

The main results are `strategy_lower`, a lower bound of order n^(4/3) for the
extra expected reward, and `precommit_optimal`, the exact benchmark paid when
the basket is specified before play. The game is recorded at https://oeis.org/A391791.
-/

namespace TwoBaskets.Lower
open Finset TwoBaskets.Upper
noncomputable section
variable {n : ℕ}

/-- The number of members of a set strictly earlier than a given draw. -/
def rank (s : Finset (Fin n)) (i : Fin n) : ℕ := (s.filter (· < i)).card

theorem rank_lt {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    rank s i < s.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact lt_irrefl i (mem_filter.mp (h hi)).2

theorem rank_strict {s : Finset (Fin n)} {i j : Fin n} (hi : i ∈ s) (h : i<j) :
    rank s i < rank s j := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨e,f⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨e,lt_trans f h⟩
  · intro hsub
    exact lt_irrefl i (mem_filter.mp (hsub (mem_filter.mpr ⟨hi,h⟩))).2

theorem rank_inj (s : Finset (Fin n)) :
    Set.InjOn (rank s) (s : Set (Fin n)) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rank_strict hi h).ne he)
  · exact h
  · exact False.elim ((rank_strict hj h).ne he.symm)

theorem rank_image (s : Finset (Fin n)) : s.image (rank s) = range s.card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (rank_lt hi)
  · rw [card_image_of_injOn (rank_inj s),card_range]

theorem sum_rank (s : Finset (Fin n)) (f : ℕ → ℝ) :
    (∑ i ∈ s, f (rank s i)) = ∑ k ∈ range s.card, f k := by
  rw [← rank_image, sum_image (rank_inj s)]

def gap (T : Fin n) := (n-T.val)/2

/-- Residual indices skip over the block of central coins already used. -/
def slot (T : Fin n) (j : ℕ) := if j < gap T then j else j+T.val

theorem slot_lt {T : Fin n} {j : ℕ} (hj : j < n-T.val) : slot T j < n := by
  unfold slot; split <;> omega

theorem slot_inj {T : Fin n} {j k : ℕ} (he : slot T j = slot T k) : j=k := by
  unfold slot at he; split at he <;> split at he <;> omega

theorem slot_ne {T : Fin n} {i : Fin n} (hi : i<T) (j : ℕ) : gap T+i.val ≠ slot T j := by
  unfold slot; split <;> omega

def prefixWalk (T : Fin n) (x : Draws n) := ∑ i ∈ Iio T, sign (x i)
def majority (T : Fin n) (x : Draws n) : Bool := decide (0 ≤ prefixWalk T x)
def wins (T : Fin n) (x : Draws n) := (Ici T).filter (fun i => x i = majority T x)
def losses (T : Fin n) (x : Draws n) := (Ici T).filter (fun i => x i ≠ majority T x)

theorem partition (T : Fin n) (x : Draws n) :
    (wins T x).card + (losses T x).card = n - T.val := by
  unfold wins losses
  rw [card_filter_add_card_filter_not,Fin.card_Ici]

/-- Use the central block in increasing order, then assign the residual indices from opposite ends. -/
def choice (T : Fin n) (x : Draws n) (i : Fin n) : ℕ :=
  if i<T then gap T + i.val
  else slot T (if x i = majority T x then n-T.val-1-rank (wins T x) i
    else rank (losses T x) i)

theorem legal_bound (T : Fin n) (x : Draws n) (i : Fin n) : choice T x i < n := by
  have h := partition T x
  unfold choice
  split
  · unfold gap; omega
  · rename_i hi
    apply slot_lt
    split
    · have := T.isLt
      omega
    · rename_i hx
      have h' := rank_lt (s:=losses T x) (i:=i)
        (mem_filter.mpr ⟨mem_Ici.mpr (le_of_not_gt hi),hx⟩)
      omega

theorem choice_injective (T : Fin n) (x : Draws n) : Function.Injective (choice T x) := by
  intro i j he
  unfold choice at he
  split at he
  · rename_i hi
    split at he
    · omega
    · exact False.elim ((slot_ne hi _) he)
  · rename_i hi
    by_cases hj : j<T
    · rw [if_pos hj] at he
      exact False.elim ((slot_ne hj _) he.symm)
    · rw [if_neg hj] at he
      have h := slot_inj he
      have hsum := partition T x
      have wi : x i = majority T x → i ∈ wins T x :=
        fun eq => mem_filter.mpr ⟨mem_Ici.mpr (le_of_not_gt hi),eq⟩
      have wj : x j = majority T x → j ∈ wins T x :=
        fun eq => mem_filter.mpr ⟨mem_Ici.mpr (le_of_not_gt hj),eq⟩
      have li : x i ≠ majority T x → i ∈ losses T x :=
        fun ne => mem_filter.mpr ⟨mem_Ici.mpr (le_of_not_gt hi),ne⟩
      have lj : x j ≠ majority T x → j ∈ losses T x :=
        fun ne => mem_filter.mpr ⟨mem_Ici.mpr (le_of_not_gt hj),ne⟩
      split at h
      · rename_i xi
        have a := rank_lt (wi xi)
        split at h
        · rename_i xj
          have b := rank_lt (wj xj)
          exact rank_inj _ (wi xi) (wj xj) (by omega)
        · rename_i xj
          have b := rank_lt (lj xj)
          omega
      · rename_i xi
        have a := rank_lt (li xi)
        split at h
        · rename_i xj
          have b := rank_lt (wj xj)
          omega
        · rename_i xj
          exact rank_inj _ (li xi) (lj xj) h

theorem majority_congr (T : Fin n) {x y : Draws n} (he : ∀ j<T,x j=y j) :
    majority T x=majority T y := by
  have h : prefixWalk T x = prefixWalk T y := sum_congr rfl (fun j hj => by rw [he j (mem_Iio.mp hj)])
  simp only [majority,h]

theorem choice_online (T : Fin n) (x y : Draws n) (i : Fin n)
    (he : ∀ j,i≥j → x j = y j) : choice T x i = choice T y i := by
  unfold choice
  by_cases hi : i<T
  · simp [hi]
  have hm := majority_congr T (x:=x) (y:=y) (fun j hj => he j (by omega))
  have hw : rank (wins T x) i = rank (wins T y) i := by
    unfold rank
    congr 1
    ext j
    by_cases hj : j < i
    · simp [wins,he j hj.le,hm,hj]
    · simp [hj]
  have hl : rank (losses T x) i = rank (losses T y) i := by
    unfold rank
    congr 1
    ext j
    by_cases hj : j < i
    · simp [losses,he j hj.le,hm,hj]
    · simp [hj]
  simp only [he i le_rfl,hm,hw,hl]

/-- A legal deterministic policy for each prefix length strictly below n. -/
def plan (T : Fin n) : Policy n where
  coin x i := ⟨choice T x i, legal_bound T x i⟩
  legal x := by
    apply Function.Injective.bijective_of_finite
    intro i j h
    exact choice_injective T x (congrArg Fin.val h)
  online x y i he := Fin.ext (choice_online T x y i he)

/-- The fourth moment follows by expanding one additional independent sign. -/
theorem fourth_moment (S : Finset (Fin n)) :
    mean (fun x : Draws n => (∑ i ∈ S, sign (x i))^4) =
      3*(S.card:ℝ)^2 - 2*S.card := by
  induction S using Finset.induction_on with
  | empty => simp [mean]
  | @insert i S hi ih =>
    have h := single_orthogonal (fun x : Draws n =>
      4*(∑ j ∈ S, sign (x j))^3 + 4*(∑ j ∈ S, sign (x j))) i (by
        intro x y h
        have hsum : ∑ j ∈ S, sign (x j) = ∑ j ∈ S, sign (y j) :=
          sum_congr rfl fun j hj => by rw [h j (by rintro rfl; contradiction)]
        rw [hsum])
    have he (x : Draws n) : (∑ j ∈ insert i S, sign (x j))^4 =
        (∑ j ∈ S, sign (x j))^4 + 6*(∑ j ∈ S, sign (x j))^2 + 1 +
        (4*(∑ j ∈ S, sign (x j))^3 + 4*(∑ j ∈ S, sign (x j))) * sign (x i) := by
      rw [sum_insert hi]
      generalize (∑ j ∈ S, sign (x j)) = a
      cases hsgn : x i <;> simp only [sign,Bool.false_eq_true,if_true,if_false] <;> ring
    simp only [he]
    rw [mean_add,mean_add,mean_add,mean_scale,h,mean_const,ih,second_moment,
      card_insert_of_notMem hi]
    push_cast
    ring

private theorem quartic_bound (x h : ℝ) (hh : 0 ≤ h) :
    (4*h^2)*x^2 ≤ x^4 + (4*h^3)*|x| := by
  have hpoly : 0 ≤ |x|^3 - 4*h^2*|x| + 4*h^3 := by
    rcases le_total |x| (2*h) with hx | hx
    · nlinarith [mul_nonneg (sq_nonneg (|x|-h)) (show 0≤|x|+2*h by positivity),
        mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hx)]
    · have hsq : 0 ≤ |x|^2-4*h^2 := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg x) hsq, pow_nonneg hh 3]
  have hz := mul_nonneg (abs_nonneg x) hpoly
  have h4 : |x|^4 = x^4 := by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]
  rw [← h4,← sq_abs x]
  linarith

/-- A fourth-moment lower bound at square times. Choosing a square simplifies rounding. -/
theorem prefix_gain {T : Fin n} {h : ℕ} (ht : T.val=h^2) (hp : 0<h) :
    (h:ℝ)/4 ≤ mean (fun x => |prefixWalk T x|) := by
  have hk : 0<(h:ℝ) := by exact_mod_cast hp
  have hm := mean_mono (n:=n) (fun x : Draws n => quartic_bound (prefixWalk T x) h hk.le)
  rw [mean_scale,mean_add,mean_scale] at hm
  unfold prefixWalk at hm ⊢
  rw [fourth_moment,second_moment,Fin.card_Iio,ht] at hm
  push_cast at hm
  apply (mul_le_mul_iff_right₀ (show 0<4*(h:ℝ)^3 by positivity)).mp
  nlinarith [sq_nonneg (h:ℝ)]

def tailWalk (T : Fin n) (x : Draws n) := ∑ i ∈ Ici T, sign (x i)

theorem tail_orth (T : Fin n) :
    mean (fun x => sign (majority T x)*tailWalk T x) = 0 := by
  apply orthogonal
  intro i hi x y he
  have hi' := mem_Ici.mp hi
  exact congrArg sign (majority_congr T (fun j hj => he j (by omega)))

theorem tail_var (T : Fin n) :
    mean (fun x => (tailWalk T x)^2) ≤ (n:ℝ) := by
  unfold tailWalk
  rw [second_moment,Fin.card_Ici]
  exact_mod_cast Nat.sub_le _ _

theorem sum_real (n : ℕ) : (∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

def value (P : Policy n) (x : Draws n) (i : Fin n) : ℝ := (P.coin x i).val + (1:ℝ)
def receive (P : Policy n) (x : Draws n) (b : Bool) (i : Fin n) :=
  if x i=b then value P x i else (0:ℝ)

theorem sum_value (P : Policy n) (x : Draws n) :
    ∑ i, value P x i = (n:ℝ)*(n+1)/2 := by
  let e := Equiv.ofBijective (P.coin x) (P.legal x)
  change ∑ i, ((e i).val + (1:ℝ)) = _
  rw [Equiv.sum_comp e (fun j : Fin n => (j.val:ℝ)+1)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)+1) n,sum_add_distrib,sum_real]
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

theorem receive_le (P : Policy n) (x : Draws n) (b : Bool) :
    ∑ i, receive P x b i ≤ payoff P x := by
  have h (i : Fin n) : receive P x b i =
      (value P x i + sign b * (sign (x i) * value P x i))/2 := by
    unfold receive
    cases b <;> cases x i <;> simp [sign]
  simp only [h]
  rw [← sum_div,sum_add_distrib,← mul_sum,sum_value]
  unfold payoff
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_right
  change sign b * diff P x ≤ |diff P x|
  cases b
  · simpa [sign] using neg_le_abs (diff P x)
  · simpa [sign] using le_abs_self (diff P x)

theorem selected_count (x : Draws n) (b : Bool) (S : Finset (Fin n)) :
    (((S.filter (fun i => x i = b)).card:ℕ):ℝ) =
      (S.card + sign b * ∑ i ∈ S, sign (x i))/2 := by
  rw [natCast_card_filter]
  have eq (i : Fin n) : (if x i=b then (1:ℝ) else 0) =
      (1 + sign b * sign (x i))/2 := by
    cases b <;> cases x i <;> norm_num [sign]
  simp only [eq,← sum_div,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

/-- Every early coin has value at least half the number of later turns. -/
theorem early_credit (T : Fin n) (x : Draws n) :
    ((n:ℝ)-T.val)*(T.val+|prefixWalk T x|)/4 ≤
       ∑ i ∈ Iio T, receive (plan T) x (majority T x) i := by
  have hm : sign (majority T x)*prefixWalk T x = |prefixWalk T x| := by
    by_cases h : 0≤prefixWalk T x
    · simp [majority,h,sign,abs_of_nonneg h]
    · simp [majority,h,sign,abs_of_neg (lt_of_not_ge h)]
  unfold receive
  rw [← sum_filter]
  calc
    _ = (((Iio T).filter (fun i => x i=majority T x)).card:ℝ)*(((n:ℝ)-T.val)/2) := by
      rw [selected_count,Fin.card_Iio]
      unfold prefixWalk at hm ⊢
      rw [hm]
      ring
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have h := mem_Iio.mp (mem_filter.mp hi).1
      change ((n:ℝ)-T.val)/2 ≤ (choice T x i : ℝ) + 1
      rw [choice,if_pos h]
      have hg : n ≤ T.val + 2*(gap T + i.val + 1) := by unfold gap; omega
      have hg' : (n:ℝ) ≤ T.val + 2*((gap T + i.val : ℕ) + (1:ℝ)) := by exact_mod_cast hg
      linarith

theorem win_value (T : Fin n) (x : Draws n) (i : Fin n) (hi : i ∈ wins T x) :
    value (plan T) x i =
      (n:ℝ)-rank (wins T x) i -
      (if n-T.val-gap T ≤ rank (wins T x) i then (T.val:ℝ) else 0) := by
  obtain ⟨he,hf⟩ := mem_filter.mp hi
  have hge := mem_Ici.mp he
  have hk := rank_lt hi
  have hsum := partition T x
  change (choice T x i:ℝ) + 1 = _
  rw [choice,if_neg (not_lt.mpr hge),if_pos hf,slot]
  split
  · rename_i hl
    rw [if_pos (by omega : n-T.val-gap T ≤ rank (wins T x) i)]
    rw [Nat.cast_sub (by omega : rank (wins T x) i ≤ n-T.val-1),
      Nat.cast_sub (by omega : 1≤n-T.val),Nat.cast_sub (by omega : T.val≤n)]
    push_cast
    ring
  · rename_i hl
    rw [if_neg (by omega : ¬n-T.val-gap T ≤ rank (wins T x) i)]
    rw [Nat.cast_add,Nat.cast_sub (by omega : rank (wins T x) i ≤ n-T.val-1),
      Nat.cast_sub (by omega : 1≤n-T.val),Nat.cast_sub (by omega : T.val≤n)]
    push_cast
    ring

/-- The preferred basket takes the r highest remaining coins. Each coin below the middle block costs t compared to taking the r highest among all n coins. -/
theorem late_credit (T : Fin n) (x : Draws n) :
    ∑ i ∈ Ici T, receive (plan T) x (majority T x) i =
      ((wins T x).card:ℝ)*n - ((wins T x).card:ℝ)*((wins T x).card-1)/2 -
      (((wins T x).card-(n-T.val-gap T):ℕ):ℝ)*T.val := by
  unfold receive
  rw [← sum_filter]
  change ∑ i ∈ wins T x, value (plan T) x i = _
  rw [sum_congr rfl (fun i hi => win_value T x i hi)]
  rw [sum_rank (wins T x) (fun k => (n:ℝ)-k-(if n-T.val-gap T ≤ k then (T.val:ℝ) else 0))]
  rw [sum_sub_distrib,sum_sub_distrib,sum_real,← sum_filter]
  have hr : ((range (wins T x).card).filter (fun k => n-T.val-gap T ≤ k)) =
      Ico (n-T.val-gap T) (wins T x).card := by ext i; simp [and_comm]
  rw [hr,sum_const,sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul]

private theorem late_count (T : Fin n) (x : Draws n) :
    ((wins T x).card:ℝ) =
      ((n:ℝ)-T.val + sign (majority T x)*tailWalk T x)/2 := by
  unfold wins tailWalk
  rw [selected_count,Fin.card_Ici,Nat.cast_sub T.isLt.le]

/-- The number of lower coins selected late is at most half the absolute late imbalance. A quadratic bound controls this cost in expectation. -/
private theorem shifted_tax (T : Fin n) (x : Draws n) :
    (((wins T x).card-(n-T.val-gap T):ℕ):ℝ)*T.val ≤
      ((T.val:ℝ)^2 + (tailWalk T x)^2)/4 := by
  let w := (wins T x).card-(n-T.val-gap T)
  by_cases hw : w=0
  · dsimp [w] at hw
    rw [hw,Nat.cast_zero,zero_mul]
    positivity
  have ha : 2*w + (n-T.val) ≤ 2*(wins T x).card := by unfold w gap at *; omega
  have hb : 2*(w:ℝ) + ((n-T.val:ℕ):ℝ) ≤ 2*((wins T x).card:ℝ) := by exact_mod_cast ha
  rw [late_count,Nat.cast_sub T.isLt.le] at hb
  have hc : 2*(w:ℝ) ≤ sign (majority T x) * tailWalk T x := by linarith
  have hd := mul_le_mul_of_nonneg_right hc (show (0:ℝ)≤T.val by positivity)
  have he := sq_nonneg ((T.val:ℝ)-sign (majority T x)*tailWalk T x)
  rw [sub_sq,mul_pow,sign_sq] at he
  change (w:ℝ)*T.val ≤ _
  nlinarith

private theorem path_calculation (n t a y r tax : ℝ)
    (hn : t≤n) (ht : 1≤t) (hr : r=(n-t+y)/2) (htax : tax≤(t^2+y^2)/4) :
    (3*n^2+n)/8 - t^2 + ((n-t)/4)*a + ((n+t+1)/4)*y - y^2 ≤
      (n-t)*(t+a)/4 + (r*n-r*(r-1)/2-tax) := by
  rw [hr]
  nlinarith [sq_nonneg y]

theorem path_credit (T : Fin n) (x : Draws n) (hT : 1≤T.val) :
    (3*(n:ℝ)^2+n)/8 - (T.val:ℝ)^2 + (((n:ℝ)-T.val)/4)*|prefixWalk T x| +
      (((n:ℝ)+T.val+1)/4)*(sign (majority T x)*tailWalk T x) - (tailWalk T x)^2 ≤
      payoff (plan T) x := by
  have h := receive_le (plan T) x (majority T x)
  have hdisj : Disjoint (Iio T) (Ici T) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    exact not_lt_of_ge (mem_Ici.mp h₂) (mem_Iio.mp h₁)
  have hcover : Iio T ∪ Ici T = univ := by ext i; simp [lt_or_ge]
  rw [← hcover,sum_union hdisj,late_credit] at h
  have hcalc := path_calculation n T.val |prefixWalk T x|
    (sign (majority T x)*tailWalk T x) (wins T x).card
    ((((wins T x).card-(n-T.val-gap T):ℕ):ℝ)*T.val)
    (by exact_mod_cast T.isLt.le) (by exact_mod_cast hT) (late_count T x)
    (by rw [mul_pow,sign_sq,one_mul]; exact shifted_tax T x)
  rw [mul_pow,sign_sq,one_mul] at hcalc
  exact hcalc.trans ((add_le_add_left (early_credit T x) _).trans h)

/-- Finite-horizon guarantee when the central block has square length. -/
theorem policy_gain (T : Fin n) (h : ℕ) (ht : T.val=h^2) (hp : 0<h) :
    (3*(n:ℝ)^2+n)/8 - (T.val:ℝ)^2 + (((n:ℝ)-T.val)/4)*(h/4:ℝ) - n ≤
      mean (payoff (plan T)) := by
  have hT : 1≤T.val := by rw [ht]; exact Nat.one_le_pow _ _ hp
  have hb := mean_mono (fun x => path_credit T x hT)
  rw [mean_sub,mean_add,mean_add,mean_const,mean_scale,mean_scale,tail_orth,mul_zero,add_zero] at hb
  have hl := prefix_gain ht hp
  have hn : (T.val:ℝ) ≤ n := by exact_mod_cast T.isLt.le
  exact le_trans (sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left hl
    (by linarith : 0≤((n:ℝ)-T.val)/4)) _) (tail_var T)) hb

private theorem scale_control (n h r : ℝ) (hn : 0<n) (hr : r≤16*h)
    (hh : 128≤h) (hc : 512*h^3≤n) (ht : 2*h^2≤n) :
    (3*n^2+n)/8 + n*r/1024 ≤
    (3*n^2+n)/8 - (h^2)^2 + ((n-h^2)/4)*(h/4) - n := by
  have hp : 0≤h := by linarith
  have p := mul_le_mul_of_nonneg_right hr hn.le
  have q := mul_le_mul_of_nonneg_right hh hn.le
  have a := mul_le_mul_of_nonneg_right hc hp
  have b := mul_le_mul_of_nonneg_right ht hp
  linarith

/-- The constructive lower bound uses h equal to the integer part of the real cube root of n divided by eight, and t equal to h squared. -/
theorem strategy_lower (n : ℕ) (large : 1024^3 ≤ n) :
    ∃ P : Policy n, (1/1024:ℝ)*(n:ℝ)^((4:ℝ)/3) ≤
      mean (payoff P) - (3*(n:ℝ)^2+n)/8 := by
  let r := (n:ℝ)^((3:ℝ)⁻¹)
  have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hc : r^3 = (n:ℝ) := by
    simpa using Real.rpow_inv_natCast_pow hn.le (n:=3) (by decide)
  have hr : 1024 ≤ r := by
    by_contra! h
    have hpow := pow_lt_pow_left₀ h (show 0≤r by unfold r; positivity) (show 3≠0 by decide)
    rw [hc] at hpow
    exact hpow.not_ge (by exact_mod_cast large)
  let h := ⌊r/8⌋₊
  have hlo : 128≤h := Nat.le_floor (by push_cast; linarith)
  have hu : (h:ℝ) ≤ r/8 := Nat.floor_le (by linarith)
  have hmore : r/8 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have h128 : 128≤(h:ℝ) := by exact_mod_cast hlo
  have hscale : 512*(h:ℝ)^3 ≤ n := by
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 8*h)
      (by linarith : 8*(h:ℝ)≤r) 3
    linarith
  have hb : 2*(h:ℝ)^2 ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right h128 (sq_nonneg (h:ℝ))]
  have hit : h^2 < n := by
    have ht : 2*h^2 ≤ n := by exact_mod_cast hb
    omega
  let T : Fin n := ⟨h^2,hit⟩
  refine ⟨plan T,?_⟩
  have hpay := policy_gain T h rfl (by omega)
  change (3*(n:ℝ)^2+n)/8 - ((h^2:ℕ):ℝ)^2 + (((n:ℝ)-((h^2:ℕ):ℝ))/4)*(h/4:ℝ) - n ≤ _ at hpay
  push_cast at hpay
  have he := scale_control n h r hn (by linarith) h128 hscale hb
  have hp : (n:ℝ)^((4:ℝ)/3)=r*n := by
    rw [show (4:ℝ)/3=(3:ℝ)⁻¹+1 by norm_num,Real.rpow_add_one hn.ne']
  rw [hp]
  linarith

/-- Payout when the basket labelled true is fixed beforehand. -/
def fixedPay (P : Policy n) (x : Draws n) := ∑ i, receive P x true i

def walk (x : Draws n) := ∑ i, sign (x i)

/-- Value of the largest r coins where r is the number of true draws. -/
def fixedMax (x : Draws n) :=
  ((3*(n:ℝ)^2+2*n)/8) + (((n:ℝ)+1)/4)*walk x - (1/8:ℝ)*(walk x)^2

private theorem min_value (S : Finset (Fin n)) :
    (S.card:ℝ)*(S.card+1)/2 ≤ ∑ i ∈ S, ((i.val:ℝ)+1) := by
  calc
    _ = ∑ i ∈ S, ((rank S i :ℝ)+1) := by
      rw [sum_rank S (fun k => (k:ℝ)+1),sum_add_distrib,sum_real]
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h : rank S i ≤ i.val := by
        rw [← Fin.card_Iio i]
        exact card_le_card (fun j hj => mem_Iio.mpr (mem_filter.mp hj).2)
      exact add_le_add_left (Nat.cast_le.mpr h) 1

/-- No assignment can give the chosen basket more than the largest possible coins for its realized number of draws. -/
theorem fixed_upper (P : Policy n) (x : Draws n) : fixedPay P x ≤ fixedMax x := by
  let S := univ.filter (fun i => x i=false)
  have hmin := min_value (S.image (P.coin x))
  rw [card_image_of_injective S (P.legal x).1, sum_image (P.legal x).1.injOn] at hmin
  have hcount : (S.card:ℝ) = ((n:ℝ)-walk x)/2 := by
    unfold S walk
    rw [selected_count]
    simp [sign,sub_eq_add_neg]
  have hfull : fixedPay P x + (∑ i ∈ S, value P x i) = (n:ℝ)*(n+1)/2 := by
    unfold fixedPay S
    rw [sum_filter,← sum_add_distrib,← sum_value P x]
    apply sum_congr rfl
    intro i _
    cases eq : x i <;> simp [receive,eq]
  rw [hcount] at hmin
  change _ ≤ ∑ i ∈ S, value P x i at hmin
  unfold fixedMax
  linarith

/-- The policy with zero central turns achieves this bound simultaneously on every draw sequence. -/
theorem fixed_attained (hn : 0<n) (x : Draws n) :
    fixedPay (plan ⟨0,hn⟩) x = fixedMax x := by
  let T : Fin n := ⟨0,hn⟩
  have hzero : Iio T = ∅ := by ext i; simp [T,Fin.lt_def]
  have hm : majority T x = true := by simp [majority,prefixWalk,hzero]
  have hfirst : Ici T = univ := by ext i; simp [T,Fin.le_def]
  have hcount : ((wins T x).card:ℝ) = ((n:ℝ)+walk x)/2 := by
    unfold wins walk
    rw [selected_count,hfirst,hm]
    simp [sign]
  have hc := late_credit T x
  rw [hfirst,hm,hcount] at hc
  change ∑ i, receive (plan T) x true i = _
  rw [hc]
  unfold fixedMax
  simp only [T,Nat.cast_zero,mul_zero,sub_zero]
  ring

theorem precommit_value (n : ℕ) : mean (fun x : Draws n => fixedMax x) =
      (3*(n:ℝ)^2+n)/8 := by
  have h0 := orthogonal (fun _ : Draws n => (1:ℝ)) univ (by intros; rfl)
  simp only [one_mul] at h0
  unfold fixedMax walk
  rw [mean_sub,mean_add,mean_const,mean_scale,mean_scale,h0,second_moment,card_univ,Fintype.card_fin]
  ring

/-- Exactly the precommitted benchmark, optimized over all admissible policies. -/
theorem precommit_optimal (n : ℕ) (hn : 0<n) :
    IsGreatest {v : ℝ | ∃ P : Policy n, v = mean (fixedPay P)} ((3*(n:ℝ)^2+n)/8) := by
  rw [← precommit_value n]
  constructor
  · exact ⟨plan ⟨0,hn⟩,by exact congrArg mean (funext (fixed_attained hn)).symm⟩
  · rintro v ⟨P,rfl⟩
    exact mean_mono (fixed_upper P)


#print axioms strategy_lower
#print axioms precommit_optimal
end
end TwoBaskets.Lower
