import Mathlib

/-!
# The large-range diagonal of the composition triangle

Alois P. Heinz defined A323111. Václav Kotěšovec conjectured in January 2019
that its nth term is asymptotic to n · 2^n / 8. Splitting the list at its unique
largest part gives an exact finite sum and an exponentially smaller remainder.
The final theorem uses the public statement's list enumerator, with a proof of
its completeness and absence of duplicates.
-/

section
open Filter Topology Finset
namespace OEIS.A323111

/-- Counts compositions of n with every part strictly larger than d. In a
nonempty composition of weight at least two, the first part is either d+1,
which can be deleted, or is larger and can be decreased by one. -/
def comp (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => if d = 0 then 1 else 0
  | n+2 => comp d (n+1) + if d ≤ n+1 then comp d (n+1-d) else 0
termination_by n => n

/-- Number of pairs of ordered compositions whose combined weight is n. -/
def pairs (d n : ℕ) : ℕ := ∑ i ∈ range (n+1), comp d i * comp d (n-i)

/-- The largest part n+m is unique in a composition of 2n with range n.
The pieces on its sides have total weight n−m and all parts at least m.
At least one remaining part must equal m. -/
def count (n : ℕ) : ℕ :=
  ∑ d ∈ range n, (pairs d (n-1-d) - pairs (d+1) (n-1-d))

private theorem comp_zero (k : ℕ) : comp 0 (k+1) = 2^k := by
  induction k with
  | zero => simp [comp]
  | succ k ih => rw [comp]; simp [ih, pow_succ]; omega

private theorem pairs_zero (k : ℕ) : pairs 0 (k+2) = (k+5)*2^k := by
  unfold pairs
  rw [sum_range_succ, sum_range_succ']
  have hmid : (∑ i ∈ range (k+1), comp 0 (i+1) * comp 0 (k+2-(i+1))) =
      (k+1) * 2^k := by
    calc _ = ∑ _i ∈ range (k+1), 2^k := by
          apply sum_congr rfl
          intro i hi
          have hh := mem_range.mp hi
          rw [show k+2-(i+1) = (k-i)+1 by omega, comp_zero, comp_zero,
            ← pow_add, show i+(k-i) = k by omega]
         _ = _ := by simp
  rw [hmid]
  simp [comp_zero, comp, pow_succ]
  ring

private theorem comp_bound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (comp d n : ℝ) ≤ (7/4 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [comp]
    | 1 => norm_num [comp, show d ≠ 0 by omega]
    | n+2 =>
      rw [comp, Nat.cast_add]
      have h1 := ih (n+1) (by omega)
      have h2 : ((if d ≤ n+1 then comp d (n+1-d) else 0 : ℕ) : ℝ) ≤ (7/4 : ℝ)^n := by
        split_ifs with h
        · exact (ih _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        · push_cast; positivity
      have h0 : 0 ≤ (7/4 : ℝ)^n := by positivity
      rw [pow_succ, pow_succ] at *
      nlinarith

private theorem pairs_bound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (pairs d n : ℝ) ≤ ((n:ℝ)+1)*(7/4 : ℝ)^n := by
  unfold pairs
  push_cast
  calc
    _ ≤ ∑ _i ∈ range (n+1), (7/4 : ℝ)^n := by
      apply sum_le_sum
      intro i hi
      have hi := mem_range.mp hi
      calc _ ≤ (7/4:ℝ)^i * (7/4:ℝ)^(n-i) :=
              mul_le_mul (comp_bound hd _) (comp_bound hd _) (by positivity) (by positivity)
           _ = _ := by rw [← pow_add, show i+(n-i) = n by omega]
    _ = _ := by simp
private theorem estimate (k : ℕ) :
    |(count (k+3) : ℝ) - ((k:ℝ)+5)*2^k| ≤
      ((k:ℝ)+3)^2 * (7/4:ℝ)^(k+2) := by
  let m := k + 2
  let tail := ∑ d ∈ range m, (pairs (d+1) (m-(d+1)) - pairs (d+2) (m-(d+1)))
  have heq : count (k+3) = tail + (pairs 0 m - pairs 1 m) := by
    unfold count
    rw [sum_range_succ']
    simp [m, tail]
  have hcommon (d t : ℕ) (hd : 1 ≤ d) (ht : t ≤ m) :
      (pairs d t : ℝ) ≤ ((m:ℝ)+1)*(7/4:ℝ)^m := by
    apply (pairs_bound hd t).trans
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ ht)
      (pow_le_pow_right₀ (by norm_num) ht) (by positivity) (by positivity)
  have htail : (tail : ℝ) ≤ (m : ℝ) * (((m:ℝ)+1)*(7/4:ℝ)^m) := by
    unfold tail
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _d ∈ range m, (((m:ℝ)+1)*(7/4:ℝ)^m) := by
        apply sum_le_sum
        intro d hd
        apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le _ _))
        exact hcommon _ _ (by omega) (by omega)
      _ = _ := by simp
  have hlo : pairs 0 m ≤ (pairs 0 m - pairs 1 m) + pairs 1 m := by omega
  have hhi := Nat.sub_le (pairs 0 m) (pairs 1 m)
  have hsmall := hcommon 1 m (by decide) le_rfl
  have hmain : (pairs 0 m : ℝ) = ((k:ℝ)+5)*2^k := by
    dsimp [m]
    exact_mod_cast pairs_zero k
  have hsum : (count (k+3) : ℝ) = (tail : ℝ) + ((pairs 0 m - pairs 1 m : ℕ) : ℝ) := by exact_mod_cast heq
  have hlo' := (Nat.cast_le (α := ℝ)).mpr hlo
  push_cast only [Nat.cast_add] at hlo'
  have hhi' := (Nat.cast_le (α := ℝ)).mpr hhi
  have hpos : 0 ≤ (7/4:ℝ)^m := by positivity
  have htpos : 0 ≤ (tail:ℝ) := by positivity
  rw [← hmain]
  apply abs_le.mpr
  constructor
  · change -(((k:ℝ)+3)^2 * (7/4:ℝ)^m) ≤ _
    dsimp [m] at hsmall hpos ⊢
    push_cast at hsmall
    nlinarith only [hsmall,hlo',hsum,htpos,hpos, mul_nonneg hpos (sq_nonneg ((k:ℝ)+2)), mul_nonneg hpos (Nat.cast_nonneg k)]
  · change _ ≤ ((k:ℝ)+3)^2 * (7/4:ℝ)^m
    dsimp [m] at htail hpos ⊢
    push_cast at htail
    nlinarith only [htail,hhi',hsum,hpos,mul_nonneg hpos (Nat.cast_nonneg k)]

/-- Václav Kotesovec's conjecture of 7 January 2019, OEIS A323111. -/
theorem asymptotic : Tendsto (fun n : ℕ => (count n : ℝ) / ((n:ℝ)*2^(n-3))) atTop (𝓝 1) := by
  let D (k : ℕ) := ((count (k+3):ℝ) - ((k:ℝ)+5)*2^k) / (((k:ℝ)+3)*2^k)
  have hD : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have he : Tendsto (fun k : ℕ => ((k:ℝ)+3)*(7/4:ℝ)^2*(7/8:ℝ)^k) atTop (𝓝 0) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (7/8:ℝ)) (by norm_num) (by norm_num)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7/8:ℝ)) (by norm_num) (by norm_num)
      have h3 := (h1.add (h2.const_mul 3)).mul_const ((7/4:ℝ)^2)
      simpa only [mul_zero, add_zero, zero_mul] using h3.congr (fun k => by ring)
    apply squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) he
    dsimp only [D]
    rw [abs_div, abs_of_pos (by positivity : 0 < ((k:ℝ)+3)*2^k)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (estimate k).trans
    rw [show (7/8:ℝ)^k = (7/4:ℝ)^k / 2^k by rw [← div_pow]; norm_num, pow_add]
    field_simp
    ring_nf
    norm_num
  have h2 : Tendsto (fun k : ℕ => 2/((k:ℝ)+3)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat (f := fun k : ℕ => (2:ℝ)/k) 3).mpr
      (tendsto_const_div_atTop_nhds_zero_nat 2)
  apply (tendsto_add_atTop_iff_nat 3).mp
  have hh := (hD.add h2).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add, zero_add] at hh
  apply hh.congr
  intro k
  dsimp [D]
  push_cast
  field_simp
  ring
end OEIS.A323111
end


open Finset
namespace OEIS.A323111

noncomputable def parts (d n : ℕ) : Finset (List ℕ) :=
  ((univ : Finset (Composition n)).image Composition.blocks).filter
    (fun l => ∀ x ∈ l, d < x)

@[simp] theorem mem_parts {d n : ℕ} {l : List ℕ} :
    l ∈ parts d n ↔ l.sum = n ∧ ∀ x ∈ l, d < x := by
  classical
  simp only [parts, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨c,rfl⟩, h⟩
    exact ⟨c.blocks_sum,h⟩
  · rintro ⟨hs,hp⟩
    exact ⟨⟨⟨l,fun h => by have := hp _ h; omega,hs⟩,rfl⟩,hp⟩

private def inc : List ℕ → List ℕ
  | [] => []
  | x::l => (x+1)::l

private theorem inc_inj : Function.Injective inc := by
  intro x y
  cases x <;> cases y <;> simp [inc]

private theorem parts_zero (d : ℕ) : parts d 0 = {[]} := by
  ext l
  cases l with
  | nil => simp
  | cons x l => simp [mem_parts]; omega

private theorem parts_one (d : ℕ) :
    parts d 1 = if d = 0 then {[1]} else ∅ := by
  ext l
  cases l with
  | nil => by_cases h : d = 0 <;> simp [h]
  | cons x l =>
    cases l with
    | nil => by_cases h : d = 0 <;> simp [h] <;> omega
    | cons y l => by_cases h : d = 0 <;> simp [h] <;> omega

private theorem parts_split (d n : ℕ) :
    parts d (n+2) = ((parts d (n+1)).image inc) ∪
      (if d ≤ n+1 then ((parts d (n+1-d)).image (List.cons (d+1))) else ∅) := by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨hs,hh⟩ := mem_parts.mp hl
    cases l with
    | nil => simp at hs
    | cons x l =>
      simp only [List.sum_cons] at hs
      simp only [List.forall_mem_cons] at hh
      by_cases hx : x = d+1
      · subst x
        have hle : d ≤ n+1 := by omega
        apply mem_union_right
        rw [if_pos hle]
        exact mem_image.mpr ⟨l,mem_parts.mpr ⟨by omega,hh.2⟩,rfl⟩
      · apply mem_union_left
        apply mem_image.mpr
        refine ⟨(x-1)::l,mem_parts.mpr ⟨by simp; omega, ?_⟩,?_⟩
        · exact List.forall_mem_cons.mpr ⟨by omega,hh.2⟩
        · simp [inc]; omega
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hh⟩ := mem_parts.mp hl
      cases l with
      | nil => simp at hs
      | cons x l =>
        simp only [List.forall_mem_cons, List.sum_cons] at hh hs
        exact mem_parts.mpr ⟨by simp [inc]; omega, List.forall_mem_cons.mpr ⟨by omega,hh.2⟩⟩
    · split_ifs at h with hle
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
        obtain ⟨hs,hh⟩ := mem_parts.mp hl
        exact mem_parts.mpr ⟨by simp; omega, List.forall_mem_cons.mpr ⟨by omega,hh⟩⟩
      · simp at h

theorem card_parts (d n : ℕ) : (parts d n).card = comp d n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [parts_zero,comp]
    | 1 => by_cases h : d = 0 <;> simp [parts_one,comp,h]
    | n+2 =>
      rw [parts_split,comp,card_union_of_disjoint]
      · rw [card_image_of_injective _ inc_inj, ih (n+1) (by omega)]
        split_ifs with h
        · rw [card_image_of_injective _ List.cons_injective, ih _ (by omega)]
        · simp
      · rw [disjoint_left]
        intro z hz hx
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
        split_ifs at hx with h
        · obtain ⟨t,ht,he⟩ := mem_image.mp hx
          obtain ⟨hs,hh⟩ := mem_parts.mp hl
          cases l with
          | nil => simp at hs
          | cons x l =>
            simp only [inc,List.cons.injEq] at he
            have := hh x (by simp)
            omega
        · simp at hx


private noncomputable def splitPairs (d m : ℕ) : Finset (List ℕ × List ℕ) :=
  (range (m+1)).biUnion (fun i => (parts d i) ×ˢ (parts d (m-i)))

private theorem mem_splitPairs {d m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ splitPairs d m ↔ p.1.sum + p.2.sum = m ∧ ∀ x ∈ p.1 ++ p.2, d < x := by
  simp only [splitPairs, mem_biUnion, mem_range, mem_product, mem_parts,List.forall_mem_append]
  constructor
  · rintro ⟨i,hi,⟨h₁,h₁'⟩,h₂,h₂'⟩
    exact ⟨by omega,h₁',h₂'⟩
  · rintro ⟨ht,h₁,h₂⟩
    exact ⟨p.1.sum,by omega,⟨rfl,h₁⟩,by omega,h₂⟩

private theorem card_splitPairs (d m : ℕ) : (splitPairs d m).card = pairs d m := by
  classical
  rw [splitPairs,card_biUnion]
  · simp [pairs,card_parts]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hpi hpj
    exact hij ((mem_parts.mp (mem_product.mp hpi).1).1.symm.trans
      (mem_parts.mp (mem_product.mp hpj).1).1)

private noncomputable def minPairs (d m : ℕ) := splitPairs d m \ splitPairs (d+1) m

private theorem mem_minPairs {d m : ℕ} {p : List ℕ × List ℕ} :
    p ∈ minPairs d m ↔ p.1.sum + p.2.sum = m ∧
      (∀ x ∈ p.1 ++ p.2, d < x) ∧ d+1 ∈ p.1 ++ p.2 := by
  rw [minPairs, mem_sdiff, mem_splitPairs, mem_splitPairs]
  constructor
  · rintro ⟨⟨hs,hp⟩,hbad⟩
    refine ⟨hs,hp,?_⟩
    by_contra h
    apply hbad ⟨hs,?_⟩
    intro x hx
    have := hp x hx
    by_contra! hle
    exact h (by rwa [show d+1 = x by omega])
  · rintro ⟨hs,hp,hm⟩
    exact ⟨⟨hs,hp⟩,fun h => (lt_irrefl _) (h.2 _ hm)⟩

private theorem card_minPairs (d m : ℕ) :
    (minPairs d m).card = pairs d m - pairs (d+1) m := by
  rw [minPairs,card_sdiff_of_subset,card_splitPairs,card_splitPairs]
  intro p h
  obtain ⟨hs,hg⟩ := mem_splitPairs.mp h
  exact mem_splitPairs.mpr ⟨hs,fun x hx => (Nat.lt_succ_self _).trans (hg x hx)⟩

private noncomputable def marked (n d : ℕ) : Finset (List ℕ) :=
  (minPairs d (n-1-d)).image (fun p => p.1 ++ (n+d+1)::p.2)

private theorem split_small {n d : ℕ} {p : List ℕ × List ℕ} (hd : d < n)
    (hp : p ∈ minPairs d (n-1-d)) {x : ℕ} (hx : x ∈ p.1 ++ p.2) : x < n := by
  have hsum := (mem_minPairs.mp hp).1
  have hle := List.single_le_sum (fun x (_ : x ∈ p.1 ++ p.2) => Nat.zero_le x) x hx
  rw [List.sum_append] at hle
  omega

private theorem split_inj {n d e : ℕ} {p q : List ℕ × List ℕ} (hd : d < n)
    (hp : p ∈ minPairs d (n-1-d))
    (heq : p.1 ++ (n+d+1)::p.2 = q.1 ++ (n+e+1)::q.2) : d = e ∧ p = q := by
  have h₁ : n+e+1 ∉ p.1 := fun hx => by
    have := split_small hd hp (List.mem_append_left p.2 hx)
    omega
  have h₂ : n+e+1 ∉ p.2 := fun hx => by
    have := split_small hd hp (List.mem_append_right p.1 hx)
    omega
  obtain ⟨h₃,h₄,h₅⟩ := (List.append_cons_inj_of_notMem h₁ h₂).mp heq
  exact ⟨by omega,Prod.ext h₃ h₅⟩

private noncomputable def allMarked (n : ℕ) : Finset (List ℕ) :=
  (range n).biUnion (marked n)

private theorem card_allMarked (n : ℕ) : (allMarked n).card = count n := by
  classical
  rw [allMarked,card_biUnion,count]
  · apply sum_congr rfl
    intro d hd
    rw [marked,card_image_of_injOn,card_minPairs]
    intro p hp q hq heq
    exact (split_inj (mem_range.mp hd) hp heq).2
  · intro d hd e he hne
    apply disjoint_left.mpr
    intro l hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,h⟩ := mem_image.mp hy
    exact hne (split_inj (mem_range.mp hd) hp h.symm).1

/-- A list has spread n when it contains both endpoints of its range. -/
def spread (l : List ℕ) (n : ℕ) : Prop :=
  ∃ a ∈ l, ∃ b ∈ l, a = b+n ∧ ∀ x ∈ l, b ≤ x ∧ x ≤ a

noncomputable def compositionCount (n : ℕ) : ℕ := by
  classical
  exact ((parts 0 (2*n)).filter (fun l => spread l n)).card

private theorem marked_iff {n : ℕ} (hn : 0 < n) {l : List ℕ} :
    l ∈ allMarked n ↔ l ∈ parts 0 (2*n) ∧ spread l n := by
  constructor
  · intro hm
    obtain ⟨d,hd,hl⟩ := mem_biUnion.mp hm
    obtain ⟨⟨p,t⟩,hp,rfl⟩ := mem_image.mp hl
    have hd := mem_range.mp hd
    obtain ⟨hs,hx,hmin⟩ := mem_minPairs.mp hp
    change p.sum+t.sum = n-1-d at hs
    change ∀ x ∈ p++t, d < x at hx
    change d+1 ∈ p++t at hmin
    have hlow : ∀ x ∈ p ++ (n+d+1)::t, d+1 ≤ x ∧ x ≤ n+d+1 := by
      intro x h
      rcases List.mem_append.mp h with h | h
      · have hpr := List.mem_append_left t h
        have := hx x hpr
        have := split_small hd hp hpr
        omega
      · rcases List.mem_cons.mp h with h | h
        · omega
        · have hpr := List.mem_append_right p h
          have := hx x hpr
          have := split_small hd hp hpr
          omega
    refine ⟨mem_parts.mpr ⟨by simp; omega, fun x h => by have := hlow x h; omega⟩,?_⟩
    refine ⟨n+d+1, List.mem_append_cons_self, d+1, ?_, by omega, hlow⟩
    simpa only [List.mem_append, List.mem_cons] using
      (show d+1 ∈ p ∨ d+1 = n+d+1 ∨ d+1 ∈ t by
        rcases List.mem_append.mp hmin with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
  · rintro ⟨hl, a,ha,b,hb,heq,hbounds⟩
    obtain ⟨hs,hpos⟩ := mem_parts.mp hl
    obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp ha
    simp only [List.sum_append, List.sum_cons] at hs
    have hbpos := hpos b hb
    have hnb : b ≤ n := by omega
    have hmin : b ∈ p++t := by
      rcases List.mem_append.mp hb with hp | ht
      · exact List.mem_append_left _ hp
      · rcases List.mem_cons.mp ht with hh | ht
        · omega
        · exact List.mem_append_right _ ht
    apply mem_biUnion.mpr
    refine ⟨b-1,mem_range.mpr (by omega),?_⟩
    apply mem_image.mpr
    refine ⟨(p,t),mem_minPairs.mpr ⟨by dsimp; omega,?_,?_⟩,?_⟩
    · intro x hx
      change x ∈ p++t at hx
      have hfull : x ∈ p ++ a::t := by
        rcases List.mem_append.mp hx with hp | ht
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
      have := hbounds x hfull
      omega
    · simpa [show b-1+1 = b by omega] using hmin
    · simp [show n+(b-1)+1 = a by omega]

theorem compositionCount_eq {n : ℕ} (hn : 0 < n) : compositionCount n = count n := by
  classical
  rw [compositionCount,← card_allMarked]
  congr 1
  ext l
  rw [mem_filter,marked_iff hn]

theorem literal_asymptotic :
    Filter.Tendsto (fun n : ℕ => (compositionCount n : ℝ) / ((n:ℝ)*2^(n-3)))
      Filter.atTop (nhds 1) := by
  apply asymptotic.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [compositionCount_eq hn]

end OEIS.A323111


namespace OMA.S_oeis_a323111

-- Definitions from the upstream conjecture, contributed by @julianibarz.
def compsAux : ℕ → ℕ → List (List ℕ)
  | 0, m => if m = 0 then [[]] else []
  | k + 1, m =>
    if m = 0 then [[]] else
      (List.range m).flatMap (fun i => (compsAux k (m - (i + 1))).map (fun l => (i + 1) :: l))

def compositions (m : ℕ) : List (List ℕ) := compsAux m m

def spreadIs (l : List ℕ) (d : ℕ) : Prop :=
  ∃ a ∈ l, ∃ b ∈ l, a = b + d ∧ ∀ x ∈ l, b ≤ x ∧ x ≤ a

instance (l : List ℕ) (d : ℕ) : Decidable (spreadIs l d) := by
  unfold spreadIs
  infer_instance

def a (n : ℕ) : ℕ := ((compositions (2 * n)).filter (fun l => decide (spreadIs l n))).length

theorem mem_compsAux (k m : ℕ) (l : List ℕ) :
    l ∈ compsAux k m ↔ l.sum = m ∧ (∀ x ∈ l, 0 < x) ∧ l.length ≤ k := by
  induction k generalizing m l with
  | zero =>
    cases l <;> by_cases h : m = 0 <;> simp [compsAux, h] <;> omega
  | succ k ih =>
    by_cases h : m = 0
    · subst m
      cases l with
      | nil => simp [compsAux]
      | cons x l =>
        simp [compsAux]
        omega
    · cases l with
      | nil => simp [compsAux,h,Ne.symm h]
      | cons x l =>
        simp only [compsAux, if_neg h, List.mem_flatMap, List.mem_range, List.mem_map,
          List.cons.injEq, List.sum_cons, List.forall_mem_cons, List.length_cons]
        constructor
        · rintro ⟨i,hi,t,ht,he,rfl⟩
          obtain ⟨hs,hp,hl⟩ := (ih _ _).mp ht
          exact ⟨by omega, ⟨by omega,hp⟩,by omega⟩
        · rintro ⟨hs,⟨hx,hp⟩,hl⟩
          exact ⟨x-1,by omega,l,(ih _ _).mpr ⟨by omega,hp,by omega⟩,by omega,rfl⟩

theorem compsAux_nodup (k m : ℕ) : (compsAux k m).Nodup := by
  induction k generalizing m with
  | zero => by_cases h : m = 0 <;> simp [compsAux,h]
  | succ k ih =>
    by_cases h : m = 0
    · simp [compsAux,h]
    · rw [compsAux, if_neg h, List.nodup_flatMap]
      refine ⟨fun i _ => (ih _).map List.cons_injective, List.nodup_range.imp ?_⟩
      intro i j hne l hi hj
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,_,he⟩ := List.mem_map.mp hj
      exact hne (by have := (List.cons.inj he).1; omega)

private theorem length_le_sum (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hp
    have := ih hl
    simp only [List.length_cons, List.sum_cons]
    omega

theorem mem_compositions (m : ℕ) (l : List ℕ) :
    l ∈ compositions m ↔ l.sum = m ∧ ∀ x ∈ l, 0 < x := by
  rw [compositions, mem_compsAux]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨hs,hp⟩ => ⟨hs,hp,hs ▸ length_le_sum _ hp⟩⟩

theorem enumerator_card {n : ℕ} {s : Finset (List ℕ)}
    (hs : ∀ l, l ∈ s ↔ l.sum = 2*n ∧ (∀ x ∈ l, 0 < x) ∧ spreadIs l n) :
    a n = s.card := by
  let words := (compositions (2*n)).filter (fun l => decide (spreadIs l n))
  have hn : words.Nodup := (compsAux_nodup (2*n) (2*n)).filter _
  have hset : words.toFinset = s := by
    ext l
    rw [hs]
    simp [words,mem_compositions,and_assoc]
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card hset)


theorem a_eq_compositionCount (n : ℕ) : a n = OEIS.A323111.compositionCount n := by
  classical
  unfold OEIS.A323111.compositionCount
  apply enumerator_card
  intro l
  change (_ ∈ Finset.filter _ _ ↔ _)
  rw [Finset.mem_filter, OEIS.A323111.mem_parts]
  exact and_assoc

/-- Kotěšovec's 2019 conjecture, using the definitions of the upstream statement. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * 2 ^ n / 8) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply OEIS.A323111.literal_asymptotic.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  change _ = (a n : ℝ) / ((n : ℝ)*2^n/8)
  rw [a_eq_compositionCount]
  have he : (2:ℝ)^n = 2^(n-3) * 2^3 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [he]
  ring_nf

#print axioms main
end OMA.S_oeis_a323111
