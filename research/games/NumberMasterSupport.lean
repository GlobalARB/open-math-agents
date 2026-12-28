import research.games.NumberMasterGrowth

/-!
# How many different offers does Number Master need?

For k+1 possible values and a horizon proportional to (k+1) k² D², the best
expected payoff lies between k² D² (c D)^k and k² D² (C D)^k up to absolute
constant factors. The finite bounds in `support_growth` use the original
two-offer score for arbitrary nonnegative real ticket values.
-/
namespace NumberMaster.Paired.Support
open Finset MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- A finite law, allowing repeated offer values and tickets of zero mass. -/
structure Law (k : ℕ) where
  v : Fin (k+1) → ℝ≥0
  p : Fin (k+1) → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Law
variable {k : ℕ} (L : Law k)

def measure : Measure ℝ≥0 :=
  ∑ i, ENNReal.ofReal (L.p i) • Measure.dirac (L.v i)

theorem probability : IsProbabilityMeasure L.measure := by
  constructor
  simp only [measure,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => L.nn i),L.total,ENNReal.ofReal_one]

def avg (f : Fin (k+1) → ℝ) := ∑ i, L.p i * f i

theorem avg_const (a : ℝ) : L.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,L.total,one_mul]

theorem avg_add (f g : Fin (k+1) → ℝ) :
    L.avg (fun i => f i + g i) = L.avg f + L.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Fin (k+1) → ℝ) :
    L.avg (fun i => f i - g i) = L.avg f - L.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_scale (a : ℝ) (f : Fin (k+1) → ℝ) :
    L.avg (fun i => a*f i) = a*L.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem avg_right (f : Fin (k+1) → ℝ) (a : ℝ) :
    L.avg (fun i => f i * a) = L.avg f * a := by
  simp only [avg,sum_mul,mul_assoc]

theorem avg_nn {f : Fin (k+1) → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ L.avg f :=
  sum_nonneg fun i _ => mul_nonneg (L.nn i) (hf i)

private theorem integral_le (F : ℝ≥0 → ℝ≥0∞) (f : Fin (k+1) → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, F (L.v i) ≤ ENNReal.ofReal (f i)) :
    (∫⁻ x, F x ∂L.measure) ≤ ENNReal.ofReal (L.avg f) := by
  rw [measure,lintegral_finsetSum_measure,avg,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (L.nn i) (hf i))]
  apply sum_le_sum
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (L.nn i)]
  exact mul_le_mul_right (h i) _

def locked (c : ℝ) := univ.filter (fun i => c < (L.v i : ℝ))
def tail (c : ℝ) := ∑ i ∈ L.locked c, L.p i
def jump (c : ℝ) (i : Fin (k+1)) := if c < (L.v i : ℝ) then 0 else (L.v i : ℝ)
def dead (c : ℝ) (i : Fin (k+1)) : ℝ := if c < (L.v i : ℝ) then 1 else 0
def pay (c : ℝ) := L.avg (L.jump c)
def risk (e c : ℝ) := e^2 + (L.tail c)^2
def inclusive (i : Fin (k+1)) := ∑ j ∈ univ.filter (fun j => L.v i ≤ L.v j), L.p j
def charge (e : ℝ) (i : Fin (k+1)) := 2 * L.p i / (e^2 + (L.inclusive i)^2)
def factor (e c : ℝ) := ∏ i ∈ L.locked c, (1 + L.charge e i)
/-- Each unaffordable ticket contributes a factor. On crossing its threshold,
the factor disappears, paying for the newly available expected reward. -/
def reserve (e c : ℝ) := (c*L.risk e c + 2*L.pay c)*L.factor e c

theorem avg_dead (c : ℝ) : L.avg (L.dead c) = L.tail c := by
  simp [avg,dead,tail,locked,sum_filter]

theorem tail_nn (c : ℝ) : 0 ≤ L.tail c := sum_nonneg (fun i _ => L.nn i)

theorem jump_nn (c : ℝ) (i : Fin (k+1)) : 0 ≤ L.jump c i := by
  unfold jump
  split <;> positivity

theorem pay_nn (c : ℝ) : 0 ≤ L.pay c := L.avg_nn (L.jump_nn c)

theorem charge_nn (e : ℝ) (i : Fin (k+1)) : 0 ≤ L.charge e i :=
  div_nonneg (by have := L.nn i; positivity) (by positivity)

theorem factor_one (e c : ℝ) : 1 ≤ L.factor e c :=
  one_le_prod (fun i _ => le_add_of_nonneg_right (L.charge_nn e i))

theorem reserve_ge (e c : ℝ) (hc : 0 ≤ c) : c*e^2 ≤ L.reserve e c := by
  have hp := L.pay_nn c
  unfold reserve risk
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (L.factor_one e c))
  nlinarith [mul_nonneg hc (sq_nonneg (L.tail c))]

/-- Compare at the new capital while freezing the set of affordable tickets.
Several values may become affordable simultaneously. -/
private theorem crosses (e c d : ℝ) (he : 0<e) (hc : 0≤c) (h : c≤d) :
    L.reserve e d ≤ (d*L.risk e c + 2*L.pay c)*L.factor e c := by
  let S := L.locked c \ L.locked d
  have sub : L.locked d ⊆ L.locked c := by
    intro i hi
    simp only [locked,mem_filter,mem_univ,true_and] at hi ⊢
    linarith
  have ht : L.tail d ≤ L.tail c := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => L.nn i)
  have hr : L.risk e d ≤ L.risk e c :=
    add_le_add le_rfl (pow_le_pow_left₀ (L.tail_nn d) ht 2)
  have hd := hc.trans h
  let R := d*L.risk e c + 2*L.pay c
  have rp : 0≤R := by unfold R risk; have := L.pay_nn c; positivity
  have one (i : Fin (k+1)) :
      2*(L.p i * L.jump d i) ≤ 2*(L.p i * L.jump c i) +
        (if i ∈ S then R*L.charge e i else 0) := by
    by_cases hs : i ∈ S
    · have ⟨hi,hi'⟩ := mem_sdiff.mp hs
      simp only [locked,mem_filter,mem_univ,true_and,not_lt] at hi hi'
      have hsub : univ.filter (fun j => L.v i ≤ L.v j) ⊆ L.locked c := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, hi.trans_le (mem_filter.mp hj).2⟩
      have hinc : L.inclusive i ≤ L.tail c :=
        sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => L.nn j)
      have hin : 0≤L.inclusive i := sum_nonneg (fun j _ => L.nn j)
      have hb : (L.v i : ℝ)*(e^2+(L.inclusive i)^2) ≤ R := by
        apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (L.pay_nn c)))
        unfold risk
        gcongr
      rw [if_pos hs,jump,jump,if_pos hi,if_neg (not_lt.mpr hi'),mul_zero,mul_zero,zero_add,
        charge,← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hb (L.nn i)]
    · have eq : L.jump d i = L.jump c i := by
        simp only [S,mem_sdiff,locked,mem_filter,mem_univ,true_and,not_and,not_not] at hs
        unfold jump
        split_ifs <;> first | rfl | solve_by_elim | exfalso; grind
      rw [if_neg hs,eq,add_zero]
  have hadd : 2*L.pay d ≤ 2*L.pay c + R*(∑ i ∈ S, L.charge e i) := by
    have aux := sum_le_sum (s:=univ) (fun i _ => one i)
    rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
      ← mul_sum,← mul_sum,← mul_sum] at aux
    exact aux
  have prod (s : Finset (Fin (k+1))) :
      1+(∑ i ∈ s, L.charge e i) ≤ ∏ i ∈ s, (1+L.charge e i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi]
      have hn : 0≤∑ j ∈ s, L.charge e j := sum_nonneg (fun j _ => L.charge_nn e j)
      have hn' := L.charge_nn e i
      nlinarith
  have split : L.factor e c = (∏ i ∈ S, (1+L.charge e i))*L.factor e d :=
    (prod_sdiff sub).symm
  rw [reserve,split,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (L.factor_one e d))
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod S) rp)
  have hr' := mul_le_mul_of_nonneg_left hr hd
  unfold R at *
  linarith

def outcome (c : ℝ) (i j : Fin (k+1)) := max (move c (L.v i)) (move c (L.v j))

theorem outcome_nn (c : ℝ) (hc : 0≤c) (i j : Fin (k+1)) : 0≤L.outcome c i j := by
  unfold outcome
  apply le_max_of_le_left
  unfold move
  split <;> positivity

def bill (e c : ℝ) (i j : Fin (k+1)) :=
  L.reserve e c - L.reserve e c * L.dead c i * L.dead c j +
    L.risk e c * L.factor e c * (L.jump c i + L.jump c j)

theorem next_reserve (e c : ℝ) (he : 0<e) (hc : 0≤c) (i j : Fin (k+1)) :
    L.reserve e (L.outcome c i j) ≤ L.bill e c i j := by
  have hr : 0 ≤ L.risk e c := by unfold risk; positivity
  have hf := zero_le_one.trans (L.factor_one e c)
  by_cases h : c < (L.v i : ℝ) ∧ c < (L.v j : ℝ)
  · have hi := not_le.mpr h.1
    have hj := not_le.mpr h.2
    simp [outcome,move,hi,hj,bill,dead,h.1,h.2,jump]
    have hz (l : Fin (k+1)) : L.jump 0 l = 0 := by
      unfold jump
      split
      · rfl
      · rename_i ha
        exact le_antisymm (not_lt.mp ha) (L.v l).coe_nonneg
    simp [reserve,pay,avg,hz]
  have eq : L.reserve e c * L.dead c i * L.dead c j = 0 := by
    unfold dead
    split_ifs <;> simp_all
  have hm (l : Fin (k+1)) : move c (L.v l) ≤ c + L.jump c l := by
    unfold move jump
    split_ifs <;> linarith
  have hl : c ≤ L.outcome c i j := by
    unfold outcome move
    split_ifs <;> simp only [le_max_iff] <;> grind [NNReal.coe_nonneg]
  have hu : L.outcome c i j ≤ c + (L.jump c i + L.jump c j) :=
    max_le (by linarith [hm i,L.jump_nn c j]) (by linarith [hm j,L.jump_nn c i])
  apply (L.crosses e c _ he hc hl).trans
  rw [bill,eq,sub_zero,reserve]
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr) hf
  linarith

theorem bill_avg (e c : ℝ) (hc : 0≤c) :
    L.avg (fun i => L.avg (L.bill e c i)) ≤ (1+e^2)*L.reserve e c := by
  unfold bill
  simp only [avg_add,avg_sub,avg_const,avg_scale,avg_right,avg_dead]
  change L.reserve e c - L.reserve e c * L.tail c * L.tail c +
    L.risk e c * L.factor e c * (L.pay c + L.pay c) ≤ _
  have ht : 0≤c*(L.risk e c)^2*L.factor e c :=
    mul_nonneg (by positivity) (zero_le_one.trans (L.factor_one e c))
  unfold reserve risk at *
  linarith

/-- Discounting by 1+e² each turn makes the reserve an upper bound. -/
theorem score_bound (e : ℝ) (he : 0<e) (n : ℕ) (c : ℝ) (hc : 0≤c) :
    score L.measure n c ≤ ENNReal.ofReal (((1+e^2)^n/e^2)*L.reserve e c) := by
  induction n generalizing c with
  | zero =>
    rw [score,pow_zero,one_div,inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (L.reserve_ge e c hc))
  | succ n ih =>
    let a := (1+e^2)^n/e^2
    have ha : 0≤a := by unfold a; positivity
    have hn (i j : Fin (k+1)) : 0 ≤ a*L.bill e c i j :=
      mul_nonneg ha (le_trans (by have := L.outcome_nn c hc i j; positivity)
        ((L.reserve_ge e _ (L.outcome_nn c hc i j)).trans (L.next_reserve e c he hc i j)))
    rw [score]
    refine le_trans (b:=ENNReal.ofReal (L.avg (fun i => L.avg (fun j => a*L.bill e c i j)))) ?_ ?_
    · apply L.integral_le _ _ (fun i => L.avg_nn (hn i))
      intro i
      apply L.integral_le _ _ (hn i)
      intro j
      apply (ih _ (L.outcome_nn c hc i j)).trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (L.next_reserve e c he hc i j) ha)
    · apply ENNReal.ofReal_le_ofReal
      simp only [avg_scale]
      apply (mul_le_mul_of_nonneg_left (L.bill_avg e c hc) ha).trans
      unfold a
      rw [pow_succ]
      exact le_of_eq (by ring)

/-- Charge all offers in the set to successive increases of 1/(e + remaining probability). -/
private theorem charges (e : ℝ) (he : 0<e) (s : Finset (Fin (k+1))) :
    ∑ i ∈ s, L.charge e i ≤ 4/e - 4/(e+∑ i ∈ s, L.p i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image s L.v hs
      let t := ∑ j ∈ s.erase i, L.p j
      have ht : 0≤t := sum_nonneg (fun j _ => L.nn j)
      have hpi := L.nn i
      have hsum : L.p i + t = ∑ j ∈ s, L.p j := add_sum_erase _ _ hi
      have hr : L.p i + t ≤ L.inclusive i := by
        rw [hsum]
        apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => L.nn j)
        exact fun j hj => mem_filter.mpr ⟨mem_univ _, hmin j hj⟩
      have hden : (e+t)*(e+(L.p i+t)) ≤ 2*(e^2+(L.inclusive i)^2) := by
        have h1 := pow_le_pow_left₀ (by positivity : 0≤L.p i+t) hr 2
        nlinarith [sq_nonneg (e-(L.p i+t)),mul_nonneg hpi (show 0≤e+(L.p i+t) by positivity)]
      have hfrac : L.charge e i ≤ 4/(e+t) - 4/(e+(L.p i+t)) := by
        unfold charge
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hden hpi]
      have hi' := ih (s.erase i) (erase_ssubset hi)
      rw [← add_sum_erase s (L.charge e) hi,← hsum]
      unfold t at *
      linarith
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem factor_bound (e : ℝ) (he : 0<e) (s : Finset (Fin (k+1))) (b : ℝ) (hb : 0<b) :
    (∏ i ∈ s, (1+L.charge e i)) ≤ b^s.card * Real.exp (((s.card:ℝ)+4/e)/b) := by
  calc
    _ ≤ ∏ i ∈ s, (b * Real.exp ((1+L.charge e i)/b)) := by
      apply prod_le_prod
      · intro i _
        exact add_nonneg zero_le_one (L.charge_nn e i)
      intro i _
      rw [← div_le_iff₀' hb]
      linarith [Real.add_one_le_exp ((1+L.charge e i)/b)]
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,← Real.exp_sum,← sum_div,sum_add_distrib,sum_const,
        nsmul_eq_mul,mul_one]
      have ht : 0≤ ∑ j ∈ s, L.p j := sum_nonneg (fun j _ => L.nn j)
      have hsum := (L.charges e he s).trans (sub_le_self _ (by positivity))
      gcongr

/-- At least one ticket can be accounted for at a constant price, because
every offer lies above or at the minimum. -/
theorem factor_start (e : ℝ) (he : 0<e) (b : ℝ) (hb : 0<b) :
    L.factor e 1 ≤ 3 * (b^k * Real.exp (((k:ℝ)+4/e)/b)) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image univ L.v univ_nonempty
  have hinc : L.inclusive i = 1 := by
    rw [inclusive,filter_true_of_mem hmin,L.total]
  have hpi : L.p i ≤ 1 := by
    rw [← L.total]
    exact single_le_sum (fun j _ => L.nn j) hi
  have hc : 1+L.charge e i ≤ 3 := by
    rw [charge,hinc]
    have : 2 * L.p i / (e^2+1^2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h0 := L.factor_bound e he (univ.erase i) b hb
  rw [card_erase_of_mem hi,card_univ,Fintype.card_fin,Nat.add_sub_cancel] at h0
  calc
    _ ≤ ∏ j, (1+L.charge e j) := by
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) (fun j _ => add_nonneg zero_le_one (L.charge_nn e j)) (fun j _ _ =>
        le_add_of_nonneg_right (L.charge_nn e j))
    _ ≤ _ := by
      rw [← mul_prod_erase _ _ hi]
      exact mul_le_mul hc h0 (prod_nonneg fun j _ => add_nonneg zero_le_one
        (L.charge_nn e j)) (by norm_num)

/-- A finite law has a bound uniform in the locations and masses of all its atoms. -/
theorem uniform (e : ℝ) (he : 0<e) (he1 : e≤1) (b : ℝ) (hb : 0<b) (n : ℕ) :
    score L.measure n 1 ≤ ENNReal.ofReal
      (12/e^2 * b^k * Real.exp (n*e^2 + ((k:ℝ)+4/e)/b)) := by
  have ht : L.tail 1 ≤ 1 := by
    rw [← L.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => L.nn i)
  have hp : L.pay 1 ≤ 1 := by
    rw [pay,avg,← L.total]
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (L.nn i) (by unfold jump; split <;> linarith [L.total])
  have h1 : 1*L.risk e 1 + 2*L.pay 1 ≤ 4 := by
    unfold risk
    nlinarith [L.tail_nn 1]
  have hpow : (1+e^2)^n ≤ Real.exp (n*e^2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (e^2)]) _
  apply (L.score_bound e he n 1 (by norm_num)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_add]
  have h2 : 0≤L.reserve e 1 := le_trans (by positivity) (L.reserve_ge e 1 (by norm_num))
  calc
    _ ≤ (Real.exp (n*e^2)/e^2)*(4*(3*(b^k * Real.exp (((k:ℝ)+4/e)/b)))) :=
      mul_le_mul (div_le_div_of_nonneg_right hpow (sq_nonneg _))
        (mul_le_mul h1 (L.factor_start e he b hb) (zero_le_one.trans (L.factor_one e 1))
          (by norm_num)) h2 (by positivity)
    _ = _ := by ring

theorem support_upper {D n : ℕ} (hk : 0<k) (hD : 0<D)
    (hi : n ≤ 512*(k+1)*k^2*(D+1)^2) :
    score L.measure n 1 ≤ ENNReal.ofReal (49152*(k:ℝ)^2*(D:ℝ)^2 *
      (257*(D:ℝ))^k * Real.exp (2*k+1)) := by
  let e := 1/(64*(k:ℝ)*D)
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hD' : (1:ℝ)≤D := by exact_mod_cast hD
  have he : 0<e := by unfold e; positivity
  have he1 : e≤1 := by unfold e; rw [div_le_one (by positivity)]; nlinarith
  have h1 : (n:ℝ)*e^2 ≤ k+1 := by
    have hhi : (n:ℝ) ≤ 512*(k+1:ℝ)*k^2*(D+1:ℝ)^2 := by exact_mod_cast hi
    have hz := pow_le_pow_left₀ (by positivity : (0:ℝ)≤D+1)
      (by linarith : (D:ℝ)+1≤2*D) 2
    have hh := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ)≤512*(k+1:ℝ)*k^2)
    unfold e
    field_simp
    linarith
  have h2 : ((k:ℝ)+4/e)/(257*D) ≤ k := by
    unfold e
    field_simp
    nlinarith
  apply (L.uniform e he he1 (257*D) (by positivity) n).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show 12/e^2 = 49152*(k:ℝ)^2*(D:ℝ)^2 by unfold e; field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

private theorem integral_ge (F : ℝ≥0 → ℝ≥0∞) (f : Fin (k+1) → ℝ)
    (h : ∀ i, ENNReal.ofReal (f i) ≤ F (L.v i)) :
    ENNReal.ofReal (L.avg f) ≤ ∫⁻ x, F x ∂L.measure := by
  have aux (s : Finset (Fin (k+1))) :
      ENNReal.ofReal (∑ i ∈ s, L.p i * f i) ≤ ∑ i ∈ s, ENNReal.ofReal (L.p i * f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  rw [measure,lintegral_finsetSum_measure]
  apply (aux _).trans
  apply sum_le_sum
  intro i _
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (L.nn i)]
  exact mul_le_mul_right (h i) _

def special (i : Fin (k+1)) : ℝ := if i=0 then 0 else 1
def penalty (j i : Fin (k+1)) : ℝ := if i=j then 1/2 else 1

private theorem special_avg : L.avg special = 1-L.p 0 := by
  have eq (i : Fin (k+1)) : L.p i * special i = L.p i - if i=0 then L.p i else 0 := by
    by_cases h : i=0 <;> simp [special,h]
  simp_rw [avg,eq,sum_sub_distrib,L.total]
  simp

private theorem penalty_avg (j : Fin (k+1)) : L.avg (penalty j) = 1-L.p j/2 := by
  have eq (i : Fin (k+1)) :
      L.p i * penalty j i = L.p i - if i=j then L.p i/2 else 0 := by
    by_cases h : i=j <;> simp [penalty,h]
    ring
  simp_rw [avg,eq,sum_sub_distrib,L.total]
  simp

private theorem one_turn (j : Fin (k+1)) (A B C : ℝ) (F : ℝ≥0 → ℝ≥0 → ℝ≥0∞)
    (h : ∀ i l, ENNReal.ofReal (A-B*special i*special l-C*penalty j i) ≤
      F (L.v i) (L.v l)) :
    ENNReal.ofReal (A-B*(1-L.p 0)^2-C*(1-L.p j/2)) ≤
      ∫⁻ x, ∫⁻ y, F x y ∂L.measure ∂L.measure := by
  have e : A-B*(1-L.p 0)^2-C*(1-L.p j/2) =
      L.avg (fun i => L.avg (fun l => A-B*special i*special l-C*penalty j i)) := by
    simp only [avg_sub,avg_scale,avg_right,avg_const,special_avg,penalty_avg]
    ring
  rw [e]
  exact L.integral_ge _ _ (fun i => L.integral_ge _ _ (h i))

/-- A block must secure r hits of a specified affordable ticket. The remaining
failure penalty is 2^r - 1. Each hit at least halves it, until it vanishes. -/
theorem block (h0 : L.v 0 = 1) (j : Fin (k+1)) (n : ℕ) (V Z : ℝ) (hV : 0≤V)
    (base : ∀ c : ℝ, Z ≤ c → ENNReal.ofReal V ≤ score L.measure n c)
    (b r : ℕ) (c : ℝ) (hc : 1≤c) (ha : (L.v j:ℝ)≤c) (hz : Z ≤ c+r*(L.v j:ℝ)) :
    ENNReal.ofReal (V*(1-b*(1-L.p 0)^2) - V*(1-L.p j/2)^b*(2^r-1)) ≤
      score L.measure (b+n) c := by
  induction b generalizing c r with
  | zero =>
    cases r with
    | zero => simpa using base c (by simpa using hz)
    | succ r =>
      rw [ENNReal.ofReal_of_nonpos]
      · exact zero_le
      simp only [Nat.cast_zero,zero_mul,sub_zero,mul_one,pow_zero]
      have hp : (2:ℝ) ≤ 2^(r+1) := le_self_pow₀ (by norm_num) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hp hV]
  | succ b ih =>
    have hle : L.p j ≤ 1 := by
      rw [← L.total]
      exact single_le_sum (fun i _ => L.nn i) (mem_univ _)
    have hb : 0≤(1-L.p j/2)^b := pow_nonneg (by linarith) _
    have hr := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=r)
    rw [show b+1+n=(b+n)+1 by omega,score]
    have e : V*(1-((b+1:ℕ):ℝ)*(1-L.p 0)^2)-V*(1-L.p j/2)^(b+1)*(2^r-1) =
        V*(1-b*(1-L.p 0)^2)-V*(1-L.p 0)^2-(V*(1-L.p j/2)^b*(2^r-1))*(1-L.p j/2) := by
      rw [Nat.cast_succ,pow_succ]
      ring
    rw [e]
    apply L.one_turn j
    intro i l
    let z := L.outcome c i l
    by_cases h : i=0 ∨ l=0
    · have hs : c≤z := by
        have hu : c≤move c (L.v 0) := by simp [h0,move,hc]
        unfold z outcome
        rcases h with rfl|rfl
        · exact le_max_of_le_left hu
        · exact le_max_of_le_right hu
      have hzero : V*special i*special l = 0 := by
        rcases h with h|h <;> simp [h,special]
      rw [hzero,sub_zero]
      by_cases eq : i=j
      · have hj : c + L.v j ≤ z := by
          unfold z outcome
          rw [eq,move,if_pos ha]
          exact le_max_left ..
        have hnext : Z ≤ z+((r-1:ℕ):ℝ)*L.v j := by
          cases r with
          | zero => simpa using le_trans (by simpa using hz : Z≤c) hs
          | succ r =>
            simp only [Nat.succ_sub_one]
            rw [Nat.cast_succ] at hz
            linarith
        apply le_trans _ (ih (r-1) z (hc.trans hs) (ha.trans hs) hnext)
        apply ENNReal.ofReal_le_ofReal
        rw [penalty,if_pos eq,mul_assoc (V*(1-L.p j/2)^b)]
        apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV hb)
        cases r with
        | zero => norm_num
        | succ r => rw [Nat.succ_sub_one,pow_succ]; linarith
      · rw [penalty,if_neg eq,mul_one]
        exact ih r z (hc.trans hs) (ha.trans hs) (by linarith)
    · have hi : i≠0 := fun e => h (Or.inl e)
      have hl : l≠0 := fun e => h (Or.inr e)
      have s : 0≤penalty j i := by unfold penalty; split <;> norm_num
      rw [show special i=1 by simp [special,hi],show special l=1 by simp [special,hl],mul_one,mul_one]
      rw [ENNReal.ofReal_of_nonpos (by
        have a : 0≤V*b*(1-L.p 0)^2 := by positivity
        have y : 0≤V*(1-L.p j/2)^b*(2^r-1)*penalty j i :=
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) s
        linarith)]
      exact zero_le

private theorem top_safe (n : ℕ) (Z : ℝ) (hall : ∀ i, (L.v i:ℝ)≤Z) (c : ℝ) (hc : Z≤c) :
    ENNReal.ofReal Z ≤ score L.measure n c := by
  induction n generalizing c with
  | zero => exact ENNReal.ofReal_le_ofReal hc
  | succ n ih =>
    rw [score]
    have hh (F : ℝ≥0 → ℝ≥0∞) (h : ∀ i, ENNReal.ofReal Z ≤ F (L.v i)) :
        ENNReal.ofReal Z ≤ ∫⁻ x, F x ∂L.measure := by
      simpa only [avg_const] using L.integral_ge F (fun _ => Z) h
    apply hh
    intro i
    apply hh
    intro j
    apply ih
    apply le_max_of_le_left
    rw [move,if_pos ((hall i).trans hc)]
    exact hc.trans (le_add_of_nonneg_right (L.v i).coe_nonneg)


private theorem stages (h0 : L.v 0 = 1) (B : ℕ)
    (z : ℕ → ℝ) (r : ℕ → ℕ)
    (z0 : ∀ j, 1 ≤ z j)
    (zv : ∀ i : Fin (k+1), (L.v i:ℝ) = z i.val)
    (zt : ∀ i, (L.v i:ℝ) ≤ z (k+1))
    (zstep : ∀ j, j<k+1 → z (j+1) ≤ z j+(r j:ℝ)*z j)
    (hp : ∀ i : Fin (k+1), 8*(r i.val:ℝ) ≤ B*L.p i)
    (hr : ∀ j, 1 ≤ r j)
    (hs : (B:ℝ)*(1-L.p 0)^2 ≤ 1/8)
    (extra t j : ℕ) (h : j+t=k+1) (c : ℝ) (hc : z j ≤ c) :
    ENNReal.ofReal ((1/2:ℝ)^t * z (k+1)) ≤ score L.measure (B*t+extra) c := by
  induction t generalizing j c with
  | zero =>
    simp only [add_zero] at h
    subst j
    simpa using L.top_safe extra _ zt c hc
  | succ t ih =>
    let V := (1/2:ℝ)^t * z (k+1)
    have hv : 0≤V := mul_nonneg (by positivity) (zero_le_one.trans (z0 _))
    let i : Fin (k+1) := ⟨j,by omega⟩
    have hbase (y : ℝ) (hy : z (j+1) ≤ y) :
        ENNReal.ofReal V ≤ score L.measure (B*t+extra) y := ih (j+1) (by omega) y hy
    have hi := zv i
    change (L.v i:ℝ) = z j at hi
    have h1 : z (j+1) ≤ c+(r j:ℝ)*L.v i := by
      rw [hi]
      exact (zstep j i.isLt).trans (add_le_add_left hc _)
    rw [Nat.mul_succ,show B*t+B+extra=B+(B*t+extra) by omega]
    apply le_trans _ (L.block h0 i _ V _ hv hbase B (r j) c ((z0 j).trans hc) (hi.trans_le hc) h1)
    apply ENNReal.ofReal_le_ofReal
    have hp' := hp i
    change 8*(r j:ℝ) ≤ B*L.p i at hp'
    have hpi : L.p i ≤ 1 := by
      rw [← L.total]
      exact single_le_sum (fun l _ => L.nn l) (mem_univ _)
    have hr' : 1≤(r j:ℝ) := by exact_mod_cast hr j
    have hx : 0 ≤ 1-L.p i/2 := by linarith
    have hpow : (1-L.p i/2)^B * (2^(r j)-1) ≤ (1/4:ℝ) := by
      calc
        _ ≤ Real.exp (-(L.p i/2))^B * (Real.exp 1)^(r j) := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (-(L.p i/2))]) _
          · apply le_trans (sub_le_self _ zero_le_one)
            exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
          · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
          · positivity
        _ ≤ Real.exp (-3) := by
          rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          rw [Real.exp_neg,inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])
    rw [pow_succ',mul_assoc,show (1/2:ℝ)^t*z (k+1) = V by rfl]
    linarith [mul_le_mul_of_nonneg_left hpow hv,mul_le_mul_of_nonneg_left hs hv]

end Law

def level (a D : ℕ) : ℕ → ℝ≥0
  | 0 => 1
  | j+1 => a * D^j

def required (a D : ℕ) : ℕ → ℕ
  | 0 => a
  | _+1 => D

def ladder (k D a : ℕ) (q : ℝ) (hq : 0≤q) (hp : k*q≤1) : Law k where
  v i := level a D i.val
  p := Ladder.weight k q
  nn := Ladder.weight_nn hq hp
  total := Ladder.weight_sum k q

/-- Each of the k higher tickets is rare. Each successful block climbs one level,
starting with unit progress at the base. -/
theorem support_lower {k D n : ℕ} (hk : 0<k) (hD : 0<D)
    (lo : 512*(k+1)*k^2*D^2 ≤ n) :
    ∃ L : Law k, ENNReal.ofReal ((1/2:ℝ)^(k+1) *
      (32*(k:ℝ)^2*(D:ℝ)^2*(D:ℝ)^k)) ≤ score L.measure n 1 := by
  let B := 512*k^2*D^2
  let a := 32*k^2*D^2
  let q : ℝ := 1/(64*(k:ℝ)^2*D)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have ha : 1 ≤ a := by unfold a; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hq : 0≤q := by unfold q; positivity
  have hp : (k:ℝ)*q ≤ 1/2 := by
    unfold q
    field_simp
    nlinarith
  let L := ladder k D a q hq (by linarith)
  refine ⟨L,?_⟩
  let z := fun i => (level a D i:ℝ)
  let r := required a D
  have zz (j : ℕ) : z (j+1) = (a:ℝ) * D^j := by simp [z,level]
  have z0 (j : ℕ) : 1 ≤ z j := by
    cases j
    · simp [z,level]
    · rw [zz]
      exact one_le_mul_of_one_le_of_one_le ha' (one_le_pow₀ hD')
  have zt (i : Fin (k+1)) : (L.v i:ℝ) ≤ z (k+1) := by
    change z i.val ≤ _
    cases hi : i.val with
    | zero => exact z0 _
    | succ j =>
      rw [zz,zz]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD' (by omega)) (by positivity)
  have zstep (j : ℕ) (_hj : j<k+1) : z (j+1) ≤ z j+(r j:ℝ)*z j := by
    cases j with
    | zero => simp [z,level,r,required]
    | succ j =>
      rw [zz,zz,pow_succ]
      change _ ≤ (a:ℝ)*D^j + (D:ℝ)*((a:ℝ)*D^j)
      nlinarith [show (0:ℝ)≤a*(D:ℝ)^j by positivity]
  have hzero : L.p 0 = 1-k*q := by simp [L,ladder,Ladder.weight]
  have hf (i : Fin (k+1)) : 8*(r i.val:ℝ) ≤ B*L.p i := by
    cases i using Fin.cases with
    | zero =>
      rw [hzero]
      change 8*(a:ℝ) ≤ _
      have lhs : 8*(a:ℝ) = B/2 := by unfold a B; push_cast; ring
      rw [lhs]
      linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) B)]
    | succ i =>
      have he : L.p i.succ = q := by simp [L,ladder,Ladder.weight]
      rw [he]
      change 8*(D:ℝ) ≤ _
      unfold B q
      push_cast
      field_simp
      exact le_of_eq (by ring)
  have hr (i : ℕ) : 1 ≤ r i := by cases i <;> first | exact ha | exact hD
  have hs : (B:ℝ)*(1-L.p 0)^2 ≤ 1/8 := by
    rw [hzero,sub_sub_cancel]
    unfold B q
    push_cast
    field_simp
    exact le_of_eq (by ring)
  have ht := L.stages rfl B z r z0 (fun _ => rfl) zt zstep hf hr hs (n-B*(k+1)) (k+1) 0
    (by omega) 1 (by simp [z,level])
  have hn : B*(k+1)≤n := by unfold B; convert lo using 1; ring
  rw [Nat.add_sub_of_le hn,zz] at ht
  unfold a at ht
  push_cast at ht
  exact ht

/-- Uniform bounds for the best scores attainable with at most k+1 atoms.
For each fixed k ≥ 1 the exponent in n is 1 + k/2. -/
theorem support_growth {k D n : ℕ} (hk : 0<k) (hD : 0<D)
    (lo : 512*(k+1)*k^2*D^2 ≤ n) (hi : n ≤ 512*(k+1)*k^2*(D+1)^2) :
    (∃ L : Law k, IsProbabilityMeasure L.measure ∧
      ENNReal.ofReal ((1/2:ℝ)^(k+1) * (32*(k:ℝ)^2*(D:ℝ)^2*(D:ℝ)^k)) ≤
        score L.measure n 1) ∧
    (∀ L : Law k, score L.measure n 1 ≤ ENNReal.ofReal
      (49152*(k:ℝ)^2*(D:ℝ)^2 * (257*(D:ℝ))^k * Real.exp (2*k+1))) := by
  obtain ⟨L,hL⟩ := support_lower hk hD lo
  exact ⟨⟨L,L.probability,hL⟩, fun M => M.support_upper hk hD hi⟩

/-- A law with too few ticket values cannot even match the explicit unrestricted
ladder at the same horizon. Thresholds below make all constants integral. -/
theorem support_needed {m n k : ℕ} (hm : 1048576 ≤ m)
    (hn : n ≤ 512*(m+1)^3) (L : Law k)
    (hL : ENNReal.ofReal ((3/2:ℝ)^m) ≤ score L.measure n 1) : m < 512*k := by
  by_contra! hk
  let e : ℝ := 1/(256*m)
  let b : ℝ := 2^16
  have hm' : (1048576:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : 512*(k:ℝ) ≤ m := by exact_mod_cast hk
  have hm0 : 0<(m:ℝ) := by linarith
  have he : 0<e := by unfold e; positivity
  have hb : 0<b := by unfold b; positivity
  have he1 : e≤1 := by unfold e; rw [div_le_one (by positivity)]; linarith
  have htime : (n:ℝ)*e^2 ≤ m/16 := by
    have hn' : (n:ℝ) ≤ 512*(m+1:ℝ)^3 := by exact_mod_cast hn
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤m+1)
      (by linarith : (m:ℝ)+1≤2*m) 3
    unfold e
    field_simp
    linarith
  have htax : ((k:ℝ)+4/e)/b ≤ m/32 := by
    unfold b e
    field_simp
    linarith
  have hpad : 12/e^2 ≤ Real.exp (m/8) := by
    have ha : 1024*(m:ℝ) ≤ Real.exp (m/16) := by
      have ha1 : (m:ℝ)/32 ≤ Real.exp (m/32) := by linarith [Real.add_one_le_exp ((m:ℝ)/32)]
      have ha2 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤m/32) ha1 2
      rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(m/32:ℝ) = m/16 by push_cast; ring] at ha2
      nlinarith [mul_le_mul_of_nonneg_right hm' hm0.le]
    have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1024*m) ha 2
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(m/16:ℝ) = m/8 by push_cast; ring] at hs
    unfold e
    field_simp
    nlinarith
  have hbase : b^k ≤ Real.exp (16*k) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ hb.le
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) 16
    rw [← Real.exp_nat_mul] at hh
    simpa [b] using hh
  have hU := hL.trans (L.uniform e he he1 b hb n)
  have hscore : (3/2:ℝ)^m ≤ Real.exp (m/4) := by
    have hc := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hU
    apply hc.trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hpad hbase
      (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsmall : Real.exp (1/4) < 3/2 := by
    have h := Real.add_one_le_exp (-(1/4))
    rw [Real.exp_neg] at h
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/4)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hh
    linarith
  have ht := pow_lt_pow_left₀ hsmall (Real.exp_pos _).le (by omega : m ≠ 0)
  rw [← Real.exp_nat_mul,show (m:ℝ)*(1/4) = m/4 by ring] at ht
  exact ht.not_ge hscore

/-- In particular, this applies to every finite-support optimizer among all
Borel probability laws, by the unrestricted construction. -/
theorem optimizer_support {m n k : ℕ} (hm : 1048576 ≤ m)
    (lo : 512*m^3 ≤ n) (hi : n ≤ 512*(m+1)^3) (L : Law k)
    (opt : ∀ μ : Measure ℝ≥0, IsProbabilityMeasure μ →
      score μ n 1 ≤ score L.measure n 1) : m < 512*k := by
  obtain ⟨μ,hμ,hscore⟩ := Ladder.cube_lower (by omega : 0 < m) lo
  exact support_needed hm hi L (hscore.trans (opt μ hμ))

#print axioms support_growth
#print axioms optimizer_support

end
end NumberMaster.Paired.Support
