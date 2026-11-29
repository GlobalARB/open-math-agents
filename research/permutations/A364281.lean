import Mathlib

/-!
# The marked-cycle asymptotic in A364281

In a permutation of [N], require distinct cycle lengths and put exactly one
of the labels equal to a cycle length in each cycle. For an ordered list of
s distinct lengths summing to N, order the distinguished labels and assign
these lengths in turn. Rotate each cycle to start at its distinguished label.
Its remaining slots can be filled in (N-s)! ways. This is Heinz's enumerator,
as also used in the project statement contributed in PR 45010.
The proof bounds the number of collisions between sizes at fixed s and sums
the normalized contributions using the summable majorant 1/(s-1)!.
-/

open Filter Topology Finset
namespace OMA.S_oeis_a364281
noncomputable section
abbrev OfLength (n k : ℕ) := {c : Composition (n + 1) // c.length = k + 1}
def partValue {n k : ℕ} (c : OfLength n k) (i : Fin (k+1)) : ℕ :=
  c.val.blocks[i.val]'(by rw [c.val.blocks_length, c.property]; exact i.isLt)
open Classical in
def allDistinct (n k : ℕ) : Finset (OfLength n k) :=
  univ.filter (fun c => Function.Injective (partValue c))
def distinctCount (n k : ℕ) : ℕ := #(allDistinct n k)
def cycleCount (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), distinctCount n k * (n-k).factorial
def Conjecture : Prop :=
  Tendsto (fun n : ℕ => (cycleCount n : ℝ) / n.factorial) atTop (𝓝 (Real.exp 1))

private def cuts (n : ℕ) : Composition (n+1) ≃ Finset (Fin n) :=
  (compositionEquiv (n+1)).trans (compositionAsSetEquiv (n+1))

private theorem length_cuts (n : ℕ) (s : Finset (Fin n)) :
    ((cuts n).symm s).length = s.card + 1 := by
  classical
  let up : Fin n ↪ Fin (n+2) := ⟨fun i => i.succ.castSucc,fun i j h => by
    apply Fin.ext
    simpa using congrArg Fin.val h⟩
  let last := Fin.last (n+1)
  have hbound : ((compositionAsSetEquiv (n+1)).symm s).boundaries =
      insert 0 (insert last (s.map up)) := by
    ext i
    change i ∈ ({x : Fin (n+2) | x = 0 ∨ x = Fin.last (n+1) ∨
      ∃ (j : Fin n) (_hj : j ∈ s), (x:ℕ) = (j:ℕ)+1} : Set (Fin (n+2))).toFinset ↔ _
    rw [Set.mem_toFinset]
    simp only [Set.mem_ofPred_eq,exists_prop, mem_insert,Finset.mem_map,last]
    constructor
    · rintro (h|h|⟨j,hj,h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,Fin.ext h.symm⟩)
    · rintro (h|h|⟨j,hj,rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
  have hlast : last ∉ s.map up := by
    simp only [Finset.mem_map,not_exists]
    intro p ⟨h,hp⟩
    have hv := congrArg Fin.val hp
    change p.val + 1 = n+1 at hv
    omega
  have hzero : (0 : Fin (n+2)) ∉ insert last (s.map up) := by
    simp only [mem_insert,Finset.mem_map, not_or,not_exists]
    refine ⟨?_,?_⟩
    · intro h
      have hh := congrArg Fin.val h
      change 0 = n+1 at hh
      omega
    · intro p ⟨h,hp⟩
      have hv := congrArg Fin.val hp
      change p.val + 1 = 0 at hv
      omega
  change ((compositionAsSetEquiv (n+1)).symm s).toComposition.length = _
  rw [CompositionAsSet.toComposition_length,CompositionAsSet.length,hbound,
    card_insert_of_notMem hzero,card_insert_of_notMem hlast,card_map]
  omega

private theorem card_ofLength (n k : ℕ) : Fintype.card (OfLength n k) = n.choose k := by
  classical
  let E := (cuts n).subtypeEquiv (p := fun (c : Composition (n+1)) => c.length = k+1)
    (q := fun s => s.card = k) (by
      intro c
      have hh := length_cuts n (cuts n c)
      rw [Equiv.symm_apply_apply] at hh
      omega)
  rw [Fintype.card_congr E]
  simp

private theorem value_sum {n k : ℕ} (c : OfLength n k) : ∑ i, partValue c i = n+1 := by
  have hv : List.ofFn (partValue c) = c.val.blocks := by
    apply List.ext_getElem
    · simp [c.val.blocks_length,c.property]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  simpa [← List.sum_ofFn] using congrArg List.sum hv |>.trans c.val.blocks_sum

private theorem value_inj {n k : ℕ} {c b : OfLength n k} (h : ∀ i, partValue c i = partValue b i) : c = b := by
  apply Subtype.ext
  apply Composition.ext
  apply List.ext_getElem
  · simp [c.val.blocks_length,b.val.blocks_length,c.property,b.property]
  · intro i hi hj
    exact h ⟨i,by simpa [c.val.blocks_length,c.property] using hi⟩

private def collision {n k : ℕ} (i j : Fin (k+1)) : Finset (OfLength n k) :=
  univ.filter (fun c => partValue c i = partValue c j)

private theorem collision_bound {n k : ℕ} {i j : Fin (k+2)} (hne : i ≠ j) :
    (collision (n:=n) i j).card ≤ (n+2)^k := by
  classical
  let S : Finset (Fin (k+2)) := (univ.erase i).erase j
  have hj : j ∈ (univ : Finset (Fin (k+2))).erase i := by simp [hne.symm]
  have hsize : S.card = k := by simp [S,card_erase_of_mem hj]
  let f (c : ↥(collision (n:=n) i j)) (t : ↥S) : Fin (n+2) :=
    ⟨partValue c.val t.val,by
      have hv := single_le_sum (s := (univ : Finset (Fin (k+2)))) (f := partValue c.val)
        (fun _ _ => Nat.zero_le _) (mem_univ t.val)
      rw [value_sum] at hv
      omega⟩
  have hf : Function.Injective f := by
    intro c b h
    have hc := (mem_filter.mp c.property).2
    have hb := (mem_filter.mp b.property).2
    have hrest (t : Fin (k+2)) (ht : t ∈ S) : partValue c.val t = partValue b.val t :=
      congrArg Fin.val (congrFun h ⟨t,ht⟩)
    have hsum : (∑ t ∈ S, partValue c.val t) = ∑ t ∈ S, partValue b.val t :=
      sum_congr rfl hrest
    have decomp (y : OfLength n (k+1)) :
        (∑ t ∈ S, partValue y t) + partValue y j + partValue y i = n+1 := calc
      _ = (∑ t ∈ univ.erase i, partValue y t) + partValue y i := by
        dsimp only [S]
        rw [sum_erase_add _ _ hj]
      _ = ∑ t, partValue y t := sum_erase_add _ _ (mem_univ i)
      _ = n+1 := value_sum y
    have hci := decomp c.val
    have hbi := decomp b.val
    apply Subtype.ext
    apply value_inj
    intro t
    by_cases hti : t = i
    · subst t; omega
    by_cases htj : t = j
    · subst t; omega
    exact hrest t (by simp [S,hti,htj])
  have H := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun,hsize] using H

private theorem distinct_le (n k : ℕ) : distinctCount n k ≤ n.choose k := by
  rw [← card_ofLength]
  exact card_le_univ _

private theorem deficit_bound (n k : ℕ) :
    n.choose (k+1) - distinctCount n (k+1) ≤ (k+2)^2*(n+2)^k := by
  classical
  let I := (univ : Finset (Fin (k+2) × Fin (k+2)))
  let C (t : Fin (k+2) × Fin (k+2)) := if t.1 = t.2 then ∅ else collision (n:=n) t.1 t.2
  have hs : (univ \ allDistinct n (k+1)) ⊆ I.biUnion C := by
    intro y hy
    have h : ¬ Function.Injective (partValue y) := by simpa [allDistinct] using (mem_sdiff.mp hy).2
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨i,j,heq,hne⟩ := h
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,by simp [C,hne,collision,heq]⟩
  have h := (card_le_card hs).trans card_biUnion_le
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_ofLength] at h
  apply h.trans
  calc
    _ ≤ ∑ _t ∈ I, (n+2)^k := by
      apply sum_le_sum
      intro t ht
      dsimp [C]
      split_ifs with hn
      · simp
      · exact collision_bound hn
    _ = _ := by simp [I,pow_two]

private theorem zero_distinct (n : ℕ) : distinctCount n 0 = 1 := by
  rw [distinctCount,allDistinct,filter_true_of_mem,card_univ,card_ofLength]
  · simp
  · intro c hc i j h
    apply Fin.ext
    omega

private def term (n k : ℕ) : ℝ := if k ≤ n then
    (distinctCount n k : ℝ)*(n-k).factorial/n.factorial else 0

private theorem choose_weight {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ)*(n-k).factorial/n.factorial = 1/(k.factorial:ℝ) := by
  have H := Nat.choose_mul_factorial_mul_factorial h
  have H' : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by exact_mod_cast H
  field_simp
  linarith only [H']

private theorem term_upper (n k : ℕ) : term n k ≤ 1/(k.factorial:ℝ) := by
  unfold term
  split_ifs with h
  · rw [← choose_weight h]
    gcongr
    exact_mod_cast distinct_le n k
  · positivity

private theorem point_bound (m k : ℕ) :
    (m+1) * ((m+(k+1)).choose (k+1) - distinctCount (m+(k+1)) (k+1)) * m.factorial ≤
      ((k+2)^2*(k+3)^k) * (m+(k+1)).factorial := by
  have h0 := deficit_bound (m+(k+1)) k
  have hp : (m+(k+1)+2)^k ≤ ((m+1)*(k+3))^k :=
    Nat.pow_le_pow_left (by nlinarith : m+(k+1)+2 ≤ (m+1)*(k+3)) _
  have hfac : m.factorial*(m+1)^(k+1) ≤ (m+(k+1)).factorial := Nat.factorial_mul_pow_le_factorial
  calc
    _ ≤ (m+1) * ((k+2)^2*((m+1)*(k+3))^k) * m.factorial := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left _ (h0.trans (Nat.mul_le_mul_left _ hp))
    _ = ((k+2)^2*(k+3)^k) * (m.factorial*(m+1)^(k+1)) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hfac

private theorem term_limit (k : ℕ) : Tendsto (term · k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  cases k with
  | zero => simp [term, zero_distinct, Nat.factorial_ne_zero]
  | succ k =>
    apply (tendsto_add_atTop_iff_nat (k+1)).mp
    have hlo : Tendsto (fun m : ℕ => 1/((k+1).factorial:ℝ) - (((k+2)^2*(k+3)^k:ℕ):ℝ)/(m+1)) atTop
        (𝓝 (1/((k+1).factorial:ℝ))) := by
      have hh := (tendsto_add_atTop_iff_nat (f := fun m : ℕ => (((k+2)^2*(k+3)^k : ℕ):ℝ)/m) 1).mpr
        (tendsto_const_div_atTop_nhds_zero_nat _)
      have hh' := (tendsto_const_nhds (x := 1/((k+1).factorial:ℝ))).sub hh
      simpa using hh'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds _ (Eventually.of_forall fun m => term_upper _ _)
    · apply Eventually.of_forall
      intro m
      have hk : k+1 ≤ m+(k+1) := by omega
      have hm1 : m+(k+1) - (k+1) = m := by omega
      have H := (Nat.cast_le (α:=ℝ)).mpr (point_bound m k)
      push_cast [Nat.cast_sub (distinct_le _ _)] at H
      rw [← choose_weight hk,term,if_pos hk,hm1]
      push_cast
      field_simp
      nlinarith only [H]

theorem result : Conjecture := by
  have hExp : HasSum (fun k : ℕ => 1/(k.factorial:ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using (NormedSpace.expSeries_div_hasSum_exp (1:ℝ))
  have H := tendsto_tsum_of_dominated_convergence hExp.summable term_limit <|
    (Eventually.of_forall fun n k => by
      have hp : 0 ≤ term n k := by unfold term; split_ifs <;> positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hp] using term_upper n k)
  rw [hExp.tsum_eq] at H
  apply H.congr
  intro n
  rw [tsum_eq_sum (s := range (n+1)) (fun k h => by
    have := mem_range.not.mp h
    simp [term,show ¬ k ≤ n by omega])]
  unfold cycleCount
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  simp [term,show k ≤ n by have := mem_range.mp hk; omega]
#print axioms result

end
end OMA.S_oeis_a364281
