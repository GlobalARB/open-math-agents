import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
namespace PermutationPenney

def pattern (i j z : ℕ) : ℕ :=
  if i < j then (if j < z then 0 else if i < z then 1 else 3)
  else if i < z then 2 else if j < z then 4 else 5

def rotate (a : Fin 6) : ℕ := #[4, 2, 5, 0, 3, 1][a.val]!

def eraseRank (i j : ℕ) : ℕ := if i < j then j-1 else j

abbrev Table := Array (Array ℤ)
def get (t : Table) (i j : ℕ) : ℤ := ((t[i]?).getD #[])[j]?.getD 0

def tabulate (n : ℕ) (f : ℕ → ℕ → ℤ) : Table :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => f i j

theorem get_tabulate {i j n : ℕ} (hi : i<n) (hj : j<n) (f : ℕ → ℕ → ℤ) :
    get (tabulate n f) i j = f i j := by
  simp [get, tabulate, hi, hj]

def step (a b h i j : ℕ) (prev : Table) (z : ℕ) : ℤ :=
  if z=i ∨ z=j then 0 else
  let w := pattern i j z
  if h=0 then (if w=b then 1 else 0) - (if w=a then 1 else 0)
  else if w=a ∨ w=b then 0 else get prev (eraseRank i j) (eraseRank i z)

/-- The last two observed ranks are fixed. At each nonterminal step the next observation is
one of the unused ranks; deleting the dropped rank keeps the residual labels consecutive. -/
def table (a b : ℕ) : ℕ → Table
  | 0 => #[]
  | h+1 => let prev := table a b h
           tabulate (h+3) fun i j => ∑ z ∈ Finset.range (h+3), step a b h i j prev z

def value (a b h i j : ℕ) : ℤ := get (table a b h) i j

def allWins (a b h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (h+2), ∑ j ∈ Finset.range (h+2),
    if i=j then 0 else value a b h i j

theorem value_succ (a b h i j : ℕ) (hi : i<h+3) (hj : j<h+3) :
    value a b (h+1) i j =
      ∑ z ∈ Finset.range (h+3), step a b h i j (table a b h) z := by
  exact get_tabulate hi hj _

def Good (a b h : ℕ) : Prop :=
  ∀ i : Fin (h+2), ∀ j : Fin (h+2), i≠j → 0 ≤ value a b h i j

instance (a b h : ℕ) : Decidable (Good a b h) := by unfold Good; infer_instance

theorem eraseRank_lt {x y m : ℕ} (hx : x<m+1) (hy : y<m+1) (hxy : x≠y) :
    eraseRank x y < m := by unfold eraseRank; split <;> omega

theorem step_nonneg {a b h i j z : ℕ} (g : Good a b h) (hp : h>0)
    (hi : i<h+3) (hj : j<h+3) (hz : z<h+3) (hne : i≠j) :
    0 ≤ step a b h i j (table a b h) z := by
  unfold step
  split
  · exact le_rfl
  rename_i hz'
  simp only [if_neg (show h≠0 by omega)]
  split
  · exact le_rfl
  have hj' := eraseRank_lt (m:=h+2) hi hj hne
  have hz'' := eraseRank_lt (m:=h+2) hi hz (by omega)
  exact g ⟨_,hj'⟩ ⟨_,hz''⟩ (by
    intro e
    have := congrArg Fin.val e
    dsimp at this
    unfold eraseRank at this
    split at this <;> split at this <;> omega)

theorem good_succ {a b h : ℕ} (g : Good a b h) (hp : 0<h) : Good a b (h+1) := by
  intro i j hij
  rw [value_succ _ _ _ _ _ i.isLt j.isLt]
  apply Finset.sum_nonneg
  intro z hz
  exact step_nonneg g hp i.isLt j.isLt (Finset.mem_range.mp hz) (by
    intro e; exact hij (Fin.ext e))

/-- One monotone type is allowed. Its order in the first two ranks will supply a positive predecessor. -/
def Witness (a b h : ℕ) : Prop := ∃ i : Fin (h+2), ∃ j : Fin (h+2),
  ((i.val<j.val ∧ a≠0 ∧ b≠0) ∨ (j.val<i.val ∧ a≠5 ∧ b≠5)) ∧
    0 < value a b h i j

instance (a b h : ℕ) : Decidable (Witness a b h) := by unfold Witness; infer_instance

theorem witness_succ {a b h : ℕ} (g : Good a b h) (w : Witness a b h) (hp : 0<h) :
    Witness a b (h+1) := by
  obtain ⟨i,j,hor,hwin⟩ := w
  have hi := i.isLt
  have hj := j.isLt
  rcases hor with ⟨hij,ha,hb⟩ | ⟨hji,ha,hb⟩
  · let ii : Fin (h+1+2) := ⟨0,by omega⟩
    let jj : Fin (h+1+2) := ⟨i.val+1,by omega⟩
    refine ⟨ii,jj,Or.inl ⟨by dsimp [ii,jj]; omega,ha,hb⟩,?_⟩
    rw [value_succ _ _ _ _ _ ii.isLt jj.isLt]
    apply lt_of_lt_of_le _ (Finset.single_le_sum
      (fun z hz => step_nonneg g hp ii.isLt jj.isLt (Finset.mem_range.mp hz)
        (by dsimp [ii,jj]; omega)) (Finset.mem_range.mpr (show j.val+1<h+3 by omega)))
    have hpat : pattern 0 (i.val+1) (j.val+1) = 0 := by simp [pattern,hij]
    simpa [step,ii,jj,show j.val≠i.val by omega,show h≠0 by omega,hpat,Ne.symm ha,
      Ne.symm hb,eraseRank,value] using hwin
  · let ii : Fin (h+1+2) := ⟨h+2,by omega⟩
    let jj : Fin (h+1+2) := ⟨i.val,by omega⟩
    refine ⟨ii,jj,Or.inr ⟨by dsimp [ii,jj]; omega,ha,hb⟩,?_⟩
    rw [value_succ _ _ _ _ _ ii.isLt jj.isLt]
    apply lt_of_lt_of_le _ (Finset.single_le_sum
      (fun z hz => step_nonneg g hp ii.isLt jj.isLt (Finset.mem_range.mp hz)
        (by dsimp [ii,jj]; omega)) (Finset.mem_range.mpr (show j.val<h+3 by omega)))
    have hpat : pattern (h+2) i.val j.val = 5 := by
      simp [pattern,show ¬h+2<i.val by omega,show ¬h+2<j.val by omega,show ¬i.val<j.val by omega]
    simpa [step,ii,jj,show j.val≠h+2 by omega,show j.val≠i.val by omega,show h≠0 by omega,
      hpat,Ne.symm ha,Ne.symm hb,eraseRank,show ¬h+2<i.val by omega,
      show ¬h+2<j.val by omega,value] using hwin

theorem allWins_pos {a b h : ℕ} (g : Good a b h) (w : Witness a b h) :
    0 < allWins a b h := by
  obtain ⟨i,j,hor,hv⟩ := w
  have hne : i.val≠j.val := by rcases hor with ⟨hle,_,_⟩ | ⟨hle,_,_⟩ <;> omega
  have nonneg (x y : ℕ) (hx : x<h+2) (hy : y<h+2) :
      0 ≤ (if x=y then 0 else value a b h x y) := by
    split
    · exact le_rfl
    · rename_i hn
      exact g ⟨x,hx⟩ ⟨y,hy⟩ (by intro e; exact hn (congrArg Fin.val e))
  unfold allWins
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (fun x hx => Finset.sum_nonneg (fun y hy => nonneg x y (Finset.mem_range.mp hx)
      (Finset.mem_range.mp hy))) (Finset.mem_range.mpr i.isLt))
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (fun y hy => nonneg i.val y i.isLt (Finset.mem_range.mp hy)) (Finset.mem_range.mpr j.isLt))
  simpa [hne] using hv

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def baseLength (a : Fin 6) : ℕ := #[4,8,7,7,8,4][a.val]!

theorem startingCertificates : ∀ a : Fin 6,
    Good a (rotate a) (baseLength a) ∧ Witness a (rotate a) (baseLength a) := by
  decide +kernel

theorem shortCertificates : ∀ a : Fin 6, ∀ j : Fin 8, 2≤j.val →
    j.val < baseLength a → 0<allWins a (rotate a) j := by
  decide +kernel

theorem thresholdPositive : ∀ a : Fin 6, 0 < baseLength a := by decide +kernel
theorem thresholdBound : ∀ a : Fin 6, baseLength a ≤ 8 := by decide +kernel

/-- For every stopping horizon n>3 and every first-player triple, the number of
rank-order plays ending with the right rotation at exactly that horizon is strictly larger. -/
theorem everyStoppingLength (a : Fin 6) (n : ℕ) (hn : 3<n) :
    0 < allWins a (rotate a) (n-2) := by
  let h := n-2
  change 0 < allWins a (rotate a) h
  by_cases hs : h < baseLength a
  · have hb := thresholdBound a
    exact shortCertificates a ⟨h,by omega⟩ (by dsimp [h]; omega) hs
  · have hl : baseLength a ≤ h := by omega
    obtain ⟨d,heq⟩ := Nat.exists_eq_add_of_le hl
    have hp := thresholdPositive a
    have cp : ∀ u, Good a (rotate a) (baseLength a+u) ∧
        Witness a (rotate a) (baseLength a+u) := by
      intro u
      induction u with
      | zero => simpa using startingCertificates a
      | succ u ih =>
        have hu : 0 < baseLength a + u := Nat.add_pos_left hp u
        exact ⟨good_succ ih.1 hu, witness_succ ih.1 ih.2 hu⟩
    rw [heq]
    exact allWins_pos (cp d).1 (cp d).2

#print axioms everyStoppingLength
/-- Every branch chooses one remaining rank. The resulting list contains one sequence of
observed triple types per ordering of the unseen ranks, retaining multiplicities. -/
def plays : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | h+1, i, j => (List.range (h+3)).flatMap fun z =>
      if z=i ∨ z=j then [] else
        (plays h (eraseRank i j) (eraseRank i z)).map (List.cons (pattern i j z))

/-- The indicated label occurs at the last window, with neither target at any earlier window. -/
def winsAtEnd (a b x : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | _+1, [] => false
  | 1, w::_ => w==x
  | h+2, w::ws => decide (w ≠ a) && decide (w ≠ b) && winsAtEnd a b x (h+1) ws

def winCount (a b x h i j : ℕ) : ℕ :=
  (plays h i j).countP (winsAtEnd a b x h)

theorem sumRange (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ z ∈ Finset.range m, f z := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

def branchCount (a b x h i j z : ℕ) : ℕ :=
  if z=i ∨ z=j then 0 else
  let w := pattern i j z
  if h=0 then (if w=x then 1 else 0)
  else if w=a ∨ w=b then 0 else winCount a b x h (eraseRank i j) (eraseRank i z)

theorem winCount_succ (a b x h i j : ℕ) :
    winCount a b x (h+1) i j = ∑ z ∈ Finset.range (h+3), branchCount a b x h i j z := by
  unfold winCount
  simp only [plays, List.countP_flatMap, sumRange, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases e : z=i ∨ z=j
  · simp [e,branchCount]
  simp only [if_neg e,branchCount,List.countP_map,Function.comp_def]
  cases h with
  | zero =>
    simp [plays,winsAtEnd]
  | succ h =>
    by_cases wa : pattern i j z = a <;> by_cases wb : pattern i j z = b <;>
      simp [winsAtEnd,wa,wb,winCount]

theorem castRangeSum (f : ℕ → ℕ) (m : ℕ) :
    ((∑ z ∈ Finset.range m, f z : ℕ) : ℤ) = ∑ z ∈ Finset.range m, (f z : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Finset.sum_range_succ,ih]

theorem castIteZero (p : Prop) [Decidable p] (n : ℕ) :
    ((if p then 0 else n : ℕ) : ℤ) = if p then 0 else (n : ℤ) := by split <;> simp

theorem value_eq_counts (a b h i j : ℕ) (hi : i<h+2) (hj : j<h+2) (hne : i≠j) :
    value a b h i j = (winCount a b b h i j : ℤ) - (winCount a b a h i j : ℤ) := by
  induction h generalizing i j with
  | zero => simp [value,get,table,winCount,plays,winsAtEnd]
  | succ h ih =>
    rw [value_succ _ _ _ _ _ hi hj,winCount_succ,winCount_succ]
    simp only [castRangeSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have hz' := Finset.mem_range.mp hz
    by_cases e : z=i ∨ z=j
    · simp [step,branchCount,e]
    have hi' := eraseRank_lt (m:=h+2) hi hj hne
    have hj' := eraseRank_lt (m:=h+2) hi hz' (by omega)
    have hn' : eraseRank i j ≠ eraseRank i z := by
      unfold eraseRank
      split <;> split <;> omega
    by_cases zero : h=0
    · simp [step,branchCount,e,zero]; split <;> split <;> simp_all
    by_cases stop : pattern i j z=a ∨ pattern i j z=b
    · simp [step,branchCount,e,zero,stop]
    simpa [value,step,branchCount,e,zero,stop] using ih _ _ hi' hj' hn'

def allRankOrderPlays (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if i=j then [] else plays (n-2) i j

theorem allRankOrderPlays_count (a b x h : ℕ) :
    (allRankOrderPlays (h+2)).countP (winsAtEnd a b x h) =
      ∑ i ∈ Finset.range (h+2), ∑ j ∈ Finset.range (h+2),
        if i=j then 0 else winCount a b x h i j := by
  unfold allRankOrderPlays
  simp only [Nat.add_sub_cancel, List.countP_flatMap, Function.comp_def,sumRange]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split <;> simp_all [winCount]

theorem everyStoppingLength_counts (a : Fin 6) (n : ℕ) (hn : 3<n) :
    (allRankOrderPlays n).countP (winsAtEnd a (rotate a) a (n-2)) <
      (allRankOrderPlays n).countP (winsAtEnd a (rotate a) (rotate a) (n-2)) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
  rw [Nat.add_comm 2 h] at *
  simp only [Nat.add_sub_cancel,allRankOrderPlays_count]
  have hv := everyStoppingLength a (h+2) hn
  simp only [Nat.add_sub_cancel,allWins] at hv
  have eq : (∑ i ∈ Finset.range (h+2), ∑ j ∈ Finset.range (h+2),
       if i=j then (0:ℤ) else value a (rotate a) h i j) =
      (∑ i ∈ Finset.range (h+2), ∑ j ∈ Finset.range (h+2),
       if i=j then (0:ℤ) else (winCount a (rotate a) (rotate a) h i j:ℤ)) -
      (∑ i ∈ Finset.range (h+2), ∑ j ∈ Finset.range (h+2),
       if i=j then (0:ℤ) else (winCount a (rotate a) a h i j:ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
    intro j hj
    by_cases e : i=j
    · simp [e]
    simp [e,value_eq_counts _ _ _ _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e]
  rw [eq] at hv
  apply Int.ofNat_lt.mp
  simpa only [castRangeSum,castIteZero] using (sub_pos.mp hv)

#print axioms everyStoppingLength_counts


/-- Inverse to erasing the symbol i from the ordered alphabet. -/
def insertRank (i j : ℕ) : ℕ := if j<i then j else j+1

theorem insert_erase {i j : ℕ} (h : i≠j) : insertRank i (eraseRank i j) = j := by
  unfold insertRank eraseRank; split <;> split <;> omega

theorem insert_lt_iff (i x y : ℕ) : insertRank i x < insertRank i y ↔ x < y := by
  unfold insertRank; split <;> split <;> omega

theorem pattern_insert (i x y z : ℕ) :
    pattern (insertRank i x) (insertRank i y) (insertRank i z) = pattern x y z := by
  simp [pattern,insert_lt_iff]

def trace (i j : ℕ) : List ℕ → List ℕ
  | [] => []
  | z::rest => pattern i j z :: trace j z rest

theorem trace_insert (i x y : ℕ) (l : List ℕ) :
    trace (insertRank i x) (insertRank i y) (l.map (insertRank i)) = trace x y l := by
  induction l generalizing x y with
  | nil => rfl
  | cons z l ih => simp [trace,pattern_insert,ih]

/-- Literal observation sequences on the ordered alphabet from zero through h+1,
with i and j already drawn. Each next observation is drawn without replacement. -/
def tails : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_ => [[]]
  | h+1,i,j => (List.range (h+3)).flatMap fun z =>
      if z=i ∨ z=j then [] else
        (tails h (eraseRank i j) (eraseRank i z)).map
          (fun rest => z :: rest.map (insertRank i))

theorem tails_trace (h i j : ℕ) (hne : i≠j) :
    (tails h i j).map (trace i j) = plays h i j := by
  induction h generalizing i j with
  | zero => rfl
  | succ h ih =>
    simp only [tails,plays,List.map_flatMap]
    congr 1
    funext z
    by_cases e : z=i ∨ z=j
    · simp [e]
    have e' : i≠z := by omega
    have hn : eraseRank i j≠eraseRank i z := by
      unfold eraseRank; split <;> split <;> omega
    rw [if_neg e,if_neg e,← ih _ _ hn,List.map_map,List.map_map]
    congr 1
    funext ls
    simp only [Function.comp_apply,trace]
    congr 1
    simpa only [insert_erase hne,insert_erase e'] using
      trace_insert i (eraseRank i j) (eraseRank i z) ls

def fullPermutations (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if i=j then [] else (tails (n-2) i j).map (fun xs => i::j::xs)

def observedTriples : List ℕ → List ℕ
  | i::j::xs => trace i j xs
  | _ => []

theorem fullPermutations_trace (n : ℕ) :
    (fullPermutations n).map observedTriples = allRankOrderPlays n := by
  simp only [fullPermutations,allRankOrderPlays,List.map_flatMap]
  congr 1; funext i
  congr 1; funext j
  by_cases e : i=j
  · simp [e]
  simp only [if_neg e,List.map_map]
  exact tails_trace _ _ _ e

theorem everyStoppingLength_permutations (a : Fin 6) (n : ℕ) (hn : 3<n) :
    (fullPermutations n).countP (fun order => winsAtEnd a (rotate a) a (n-2) (observedTriples order)) <
    (fullPermutations n).countP (fun order => winsAtEnd a (rotate a) (rotate a) (n-2) (observedTriples order)) := by
  have hv := everyStoppingLength_counts a n hn
  rw [← fullPermutations_trace,List.countP_map,List.countP_map] at hv
  exact hv

#print axioms everyStoppingLength_permutations

theorem erase_insert (i x : ℕ) : eraseRank i (insertRank i x) = x := by
  unfold eraseRank insertRank; split <;> split <;> omega

theorem insert_injective (i : ℕ) : Function.Injective (insertRank i) :=
  Function.LeftInverse.injective (erase_insert i)

theorem insert_ne (i x : ℕ) : insertRank i x ≠ i := by
  unfold insertRank; split <;> omega

theorem range_partition (i m : ℕ) (hi : i<m+1) :
    (i::(List.range m).map (insertRank i)).Perm (List.range (m+1)) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_range)).mpr
  · intro x
    simp only [List.mem_cons,List.mem_map,List.mem_range]
    constructor
    · rintro (rfl | ⟨v,hv,rfl⟩)
      · omega
      · unfold insertRank; split <;> omega
    · intro hx
      by_cases e : x=i
      · exact Or.inl e
      · exact Or.inr ⟨eraseRank i x,eraseRank_lt hi hx (Ne.symm e),insert_erase (Ne.symm e)⟩
  · simp only [List.nodup_cons,List.mem_map,List.mem_range,not_exists,not_and]
    exact ⟨fun x _ => insert_ne i x,(List.nodup_range).map (insert_injective i)⟩

theorem tails_mem_iff (h i j : ℕ) (hi : i<h+2) (hj : j<h+2) (hn : i≠j) (w : List ℕ) :
    w ∈ tails h i j ↔ (i::j::w).Perm (List.range (h+2)) := by
  induction h generalizing i j w with
  | zero =>
    have ij : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by omega
    rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      constructor
      · simp [tails]; intro e; subst w; decide
      · intro p
        have hl := p.length_eq
        simp at hl
        simpa [tails] using hl
  | succ h ih =>
    constructor
    · intro hw
      simp only [tails,List.mem_flatMap,List.mem_range] at hw
      obtain ⟨z,hz,hw⟩ := hw
      split at hw
      · simp at hw
      rename_i en
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have hni : i≠z := by omega
      have hn' : eraseRank i j≠eraseRank i z := by unfold eraseRank; split <;> split <;> omega
      have inner := (ih _ _ (eraseRank_lt hi hj hn) (eraseRank_lt hi hz hni) hn' v).mp hv
      have src := (inner.map (insertRank i)).cons i
      simpa [insert_erase hn,insert_erase hni] using src.trans (range_partition i (h+2) hi)
    · intro hp
      cases w with
      | nil =>
        have hl := hp.length_eq; simp at hl
      | cons z l =>
        have nd := hp.nodup_iff.mpr List.nodup_range
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        have hni : i≠z := nd.1.2.1
        have hnz : j≠z := nd.2.1.1
        have hil : i∉l := nd.1.2.2
        have hz : z<h+3 := List.mem_range.mp (hp.mem_iff.mp (by simp))
        have hn' : eraseRank i j≠eraseRank i z := by unfold eraseRank; split <;> split <;> omega
        have p := (hp.trans (range_partition i (h+2) hi).symm).cons_inv
        have p' := p.map (eraseRank i)
        simp only [List.map_cons,List.map_map,Function.comp_def,erase_insert,List.map_id'] at p'
        have hv := (ih _ _ (eraseRank_lt hi hj hn) (eraseRank_lt hi hz hni) hn' (l.map (eraseRank i))).mpr p'
        simp only [tails,List.mem_flatMap,List.mem_range]
        refine ⟨z,hz,?_⟩
        rw [if_neg (show ¬(z=i ∨ z=j) by omega)]
        refine List.mem_map.mpr ⟨_,hv,?_⟩
        simp only [List.map_map,List.cons.injEq,true_and]
        conv_rhs => rw [← List.map_id l]
        apply List.map_congr_left
        intro x hx
        have hix : i≠x := by intro eq; subst x; exact hil hx
        exact insert_erase hix

theorem tagged_nodup (n : ℕ) (f : ℕ → List (List ℕ)) (tag : List ℕ → Option ℕ)
    (nd : ∀ i<n, (f i).Nodup)
    (hasTag : ∀ i, ∀ l ∈ f i, tag l=some i) :
    ((List.range n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i hi => nd i (List.mem_range.mp hi),?_⟩
  apply List.nodup_range.imp
  intro x y hne l hl hl'
  exact hne (Option.some.inj ((hasTag x l hl).symm.trans (hasTag y l hl')))

theorem tails_nodup (h i j : ℕ) : (tails h i j).Nodup := by
  induction h generalizing i j with
  | zero => simp [tails]
  | succ h ih =>
    unfold tails
    apply tagged_nodup _ _ List.head?
    · intro z hz
      split
      · simp
      · apply (ih _ _).map
        intro l m eq
        exact List.map_injective_iff.mpr (insert_injective i) (List.cons.inj eq).2
    · intro z l hl
      split at hl
      · simp at hl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl; rfl

theorem full_nodup (n : ℕ) : (fullPermutations n).Nodup := by
  unfold fullPermutations
  apply tagged_nodup _ _ List.head?
  · intro i hi; apply tagged_nodup _ _ (fun l => l[1]?)
    · intro j hj; split
      · simp
      · apply (tails_nodup _ _ _).map
        intro l m e; exact (List.cons.inj (List.cons.inj e).2).2
    · intro j l hl; split at hl
      · simp at hl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl; rfl
  · intro i l hl; obtain ⟨j,_,hl⟩ := List.mem_flatMap.mp hl
    split at hl
    · simp at hl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl; rfl

theorem exact_permutation_sample (h : ℕ) :
    (fullPermutations (h+2)).Perm (List.range (h+2)).permutations := by
  apply (List.perm_ext_iff_of_nodup (full_nodup _) (List.nodup_permutations _ List.nodup_range)).mpr
  intro w
  rw [List.mem_permutations]
  simp only [fullPermutations,Nat.add_sub_cancel,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,hw⟩
    split at hw
    · simp at hw
    rename_i hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (tails_mem_iff h i j hi hj hn v).mp hv
  · intro hp
    cases w with
    | nil => have hl := hp.length_eq; simp at hl
    | cons i w =>
      cases w with
      | nil => have hl := hp.length_eq; simp at hl
      | cons j w =>
        have hi := List.mem_range.mp (hp.mem_iff.mp (show i∈i::j::w by simp))
        have hj := List.mem_range.mp (hp.mem_iff.mp (show j∈i::j::w by simp))
        have hn : i≠j := by
          have nd := hp.nodup_iff.mpr List.nodup_range
          exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        refine ⟨i,hi,j,hj,?_⟩
        rw [if_neg hn]
        exact List.mem_map.mpr ⟨w,(tails_mem_iff _ _ _ hi hj hn w).mpr hp,rfl⟩

theorem everyStoppingLength_standard (a : Fin 6) (n : ℕ) (hn : 3<n) :
    (List.range n).permutations.countP (fun order => winsAtEnd a (rotate a) a (n-2) (observedTriples order)) <
    (List.range n).permutations.countP (fun order => winsAtEnd a (rotate a) (rotate a) (n-2) (observedTriples order)) := by
  have ehn : (n-2)+2=n := by omega
  have hp := ehn ▸ exact_permutation_sample (n-2)
  have hw := everyStoppingLength_permutations a n hn
  simpa only [hp.countP_eq] using hw

#print axioms everyStoppingLength_standard

theorem pattern_lt_six (x y z : ℕ) : pattern x y z < 6 := by
  unfold pattern; split_ifs <;> decide

theorem rotate_pattern (x y z : ℕ) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    rotate ⟨pattern x y z,pattern_lt_six x y z⟩ = pattern z x y := by
  by_cases c₁ : x<y <;> by_cases c₂ : y<z <;> by_cases c₃ : x<z <;>
    by_cases c₄ : z<x <;> by_cases c₅ : z<y <;> by_cases c₆ : y<x <;>
    first | omega | (simp only [pattern, rotate, c₁, c₂, c₃, c₄, c₅, if_true, if_false]; decide)

/-- For each ordered triple of distinct values and every n>3, more permutations of
0,…,n−1 first hit its cyclic rotation on the last window than first hit the original. -/
theorem rightRotation_wins_at_every_stopping_length
    (x y z n : ℕ) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) (hn : 3<n) :
    let a := pattern x y z
    let b := pattern z x y
    (List.range n).permutations.countP (fun order => winsAtEnd a b a (n-2) (observedTriples order)) <
    (List.range n).permutations.countP (fun order => winsAtEnd a b b (n-2) (observedTriples order)) := by
  simpa only [rotate_pattern x y z hxy hyz hxz] using
    everyStoppingLength_standard ⟨pattern x y z,pattern_lt_six x y z⟩ n hn

#print axioms rightRotation_wins_at_every_stopping_length

end PermutationPenney
