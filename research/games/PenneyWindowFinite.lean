import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Uniform approximation of the exact Conway formula (Drexel, Peng and Richey,
Theorem 4, Equation 6; arXiv:2409.19195, Theorem 2.3). The formula gives the
strict win probability whenever neither of the two words contains the other. -/
namespace GlobalARB.PenneyWindow
open Finset Filter Topology

def mass (p : ℝ) : List Bool → ℝ
  | [] => 1
  | b::w => (if b then p else 1-p)*mass p w

def overlaps (x y : List Bool) : Finset ℕ :=
  (Icc 1 (min x.length y.length)).filter (fun k => x.drop (x.length-k) = y.take k)

noncomputable def total (p : ℝ) (y : List Bool) (t : Finset ℕ) : ℝ :=
  ∑ k ∈ t, (mass p (y.take k))⁻¹

noncomputable def corr (p : ℝ) (x y : List Bool) := total p y (overlaps x y)

/-- Exact strict-win formula for non-containing pairs, as in equation (6). -/
noncomputable def conwayWin (p : ℝ) (v w : List Bool) : ℝ :=
  (corr p w w - corr p w v) /
    ((corr p w w - corr p w v)+(corr p v v - corr p v w))

/-- No long proper self overlap or long overlap in either direction. -/
def Short (K : ℕ) (v w : List Bool) : Prop :=
  (∀ k ∈ (overlaps v v).erase v.length, k ≤ K) ∧
  (∀ k ∈ (overlaps w w).erase w.length, k ≤ K) ∧
  (∀ k ∈ overlaps v w, k ≤ K) ∧ (∀ k ∈ overlaps w v, k ≤ K)

private theorem mass_bounds {p : ℝ} (hlo : 1/3 ≤ p) (hhi : p ≤ 2/3) (w : List Bool) :
    (1/3:ℝ)^w.length ≤ mass p w ∧ mass p w ≤ (2/3:ℝ)^w.length := by
  induction w with
  | nil => simp [mass]
  | cons b w ih =>
    simp only [List.length_cons, pow_succ, mass]
    have h : (1/3:ℝ) ≤ (if b then p else 1-p) ∧ (if b then p else 1-p) ≤ 2/3 := by
      cases b <;> simp <;> constructor <;> linarith
    constructor
    · rw [mul_comm _ (1/3)]
      exact mul_le_mul h.1 ih.1 (by positivity) (by linarith [h.1])
    · rw [mul_comm _ (2/3)]
      exact mul_le_mul h.2 ih.2 (by exact le_trans (by positivity) ih.1) (by norm_num)

private theorem mass_pos {p : ℝ} (hlo : 1/3 ≤ p) (hhi : p ≤ 2/3) (w : List Bool) :
    0 < mass p w := lt_of_lt_of_le (by positivity) (mass_bounds hlo hhi w).1

private noncomputable def cap (K : ℕ) : ℝ := (K+1)*3^K

private theorem total_bounds {K : ℕ} {p : ℝ} (hlo : 1/3 ≤ p) (hhi : p ≤ 2/3)
    (y : List Bool) (t : Finset ℕ) (ht : ∀ k∈t, k≤K) :
    0≤total p y t ∧ total p y t ≤ cap K := by
  unfold total
  constructor
  · exact sum_nonneg (fun k _ => (inv_pos.mpr (mass_pos hlo hhi _)).le)
  · have hc : t.card ≤ K+1 := by
      have := Finset.card_le_card (show t⊆range (K+1) from
        fun k hk => mem_range.mpr (Nat.lt_succ_of_le (ht k hk)))
      simpa using this
    calc
      _ ≤ t.card • (3:ℝ)^K := sum_le_card_nsmul _ _ _ (fun k hk => by
        have hl : (y.take k).length ≤ K := (List.length_take_le _ _).trans (ht k hk)
        have h := inv_anti₀ (by positivity : (0:ℝ)<(1/3:ℝ)^(y.take k).length) (mass_bounds hlo hhi _).1
        calc
          _ ≤ _ := h
          _ = (3:ℝ)^(y.take k).length := by rw [← inv_pow]; norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hl)
      _ ≤ _ := by
        simp only [nsmul_eq_mul,cap]
        gcongr
        exact_mod_cast hc

private theorem self_split {p : ℝ} {v : List Bool} (hv : 0<v.length) :
    corr p v v = (mass p v)⁻¹ + total p v ((overlaps v v).erase v.length) := by
  have hm : v.length ∈ overlaps v v := by simpa [overlaps] using (show 1≤v.length by omega)
  unfold corr total
  rw [←Finset.add_sum_erase _ _ hm]
  simp

private theorem perturb {A B x y E : ℝ} (hA : 0<A) (hB : 0<B) (hE : 0≤E)
    (hx : |x-A|≤E) (hy : |y-B|≤E) (h : 2*E ≤ B) :
    |x/(x+y) - A/(A+B)| ≤ E/A := by
  have hxa := abs_le.mp hx
  have hya := abs_le.mp hy
  have hden : A ≤ x+y := by linarith
  have hpos : 0<x+y := hA.trans_le hden
  have hab : 0<A+B := by positivity
  have he : x/(x+y)-A/(A+B) = (B*(x-A)-A*(y-B))/((x+y)*(A+B)) := by
    field_simp; ring
  rw [he,abs_div,abs_of_pos (mul_pos hpos hab)]
  calc
    _ ≤ (E*(A+B))/((x+y)*(A+B)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ |B*(x-A)|+|A*(y-B)| := abs_sub _ _
        _ ≤ B*E+A*E := by simp only [abs_mul,abs_of_pos hA,abs_of_pos hB]; gcongr
        _ = _ := by ring
    _ = E/(x+y) := by field_simp
    _ ≤ E/A := div_le_div_of_nonneg_left hE hA hden

noncomputable def error (K : ℕ) : ℝ := (K+1)*(16/27:ℝ)^K

private theorem relative_cap {p : ℝ} (hlo : 1/3≤p) (hhi : p≤2/3) {K : ℕ}
    (w : List Bool) (hw : 4*K ≤ w.length) : cap K * mass p w ≤ error K := by
  have he := (mass_bounds hlo hhi w).2.trans
    (pow_le_pow_of_le_one (by norm_num : 0≤(2/3:ℝ)) (by norm_num) hw)
  calc
    _ ≤ cap K * (2/3:ℝ)^(4*K) := mul_le_mul_of_nonneg_left he (by unfold cap; positivity)
    _ = _ := by
      rw [cap,error,pow_mul,mul_assoc,←mul_pow]
      norm_num

theorem conway_uniform_error {p : ℝ} (hlo : 1/3 ≤ p) (hhi : p ≤ 2/3)
    {K : ℕ} {v w : List Bool} (hv : 0<v.length) (hw : 0<w.length)
    (hvl : 4*K ≤ v.length) (hwl : 4*K ≤ w.length) (hs : Short K v w)
    (he : 2*error K ≤ 1) :
    |conwayWin p v w - mass p v/(mass p v + mass p w)| ≤ error K := by
  have hvp := mass_pos hlo hhi v
  have hwp := mass_pos hlo hhi w
  obtain ⟨hva,hwa,hvw,hwv⟩ := hs
  have hvb := total_bounds hlo hhi v _ hva
  have hwb := total_bounds hlo hhi w _ hwa
  have hvwb := total_bounds hlo hhi w _ hvw
  have hwvb := total_bounds hlo hhi v _ hwv
  have recV := self_split (p:=p) hv
  have recW := self_split (p:=p) hw
  have hvv := relative_cap hlo hhi v hvl
  have hww := relative_cap hlo hhi w hwl
  have pV : 2*cap K ≤ (mass p v)⁻¹ := by
    rw [←one_div, le_div_iff₀ hvp]
    linarith
  have ha : |(corr p w w - corr p w v) - (mass p w)⁻¹| ≤ cap K := by
    rw [recW]
    change |(mass p w)⁻¹ + _ - total p v (overlaps w v) - (mass p w)⁻¹| ≤ _
    exact abs_le.mpr ⟨by linarith [hwb.1,hwvb.2],by linarith [hwb.2,hwvb.1]⟩
  have hb : |(corr p v v - corr p v w) - (mass p v)⁻¹| ≤ cap K := by
    rw [recV]
    change |(mass p v)⁻¹ + _ - total p w (overlaps v w) - (mass p v)⁻¹| ≤ _
    exact abs_le.mpr ⟨by linarith [hvb.1,hvwb.2],by linarith [hvb.2,hvwb.1]⟩
  have hh := perturb (inv_pos.mpr hwp) (inv_pos.mpr hvp) (by unfold cap; positivity) ha hb pV
  have iden : (mass p w)⁻¹/((mass p w)⁻¹+(mass p v)⁻¹) =
      mass p v/(mass p v + mass p w) := by field_simp
  rw [iden, div_inv_eq_mul] at hh
  exact hh.trans hww

theorem error_tendsto : Tendsto error atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : 0≤(16/27:ℝ)) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(16/27:ℝ)) (by norm_num)
  unfold error
  simpa [add_mul] using h1.add h2

#print axioms conway_uniform_error
#print axioms error_tendsto
abbrev Word (n : ℕ) := Fin n → Bool

private theorem overlap_letter {m l k : ℕ} (v : Word m) (w : Word l)
    (h : k∈overlaps (List.ofFn v) (List.ofFn w)) (j : ℕ) (hj : j<k) :
    v ⟨m-k+j,by
      have h' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
      simp only [List.length_ofFn,le_min_iff] at h'
      omega⟩ =
    w ⟨j,by
      have h' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
      simp only [List.length_ofFn,le_min_iff] at h'
      omega⟩ := by
  have h' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  simp only [List.length_ofFn,le_min_iff] at h'
  have he := congrArg (fun x : List Bool => x[j]?) (Finset.mem_filter.mp h).2
  simp only [List.length_ofFn,List.getElem?_drop,List.getElem?_take_of_lt hj,
    List.getElem?_ofFn,dif_pos (by omega : m-k+j<m),dif_pos (by omega : j<l),Option.some.injEq] at he
  exact he

theorem self_overlap_count (n k : ℕ) (hk : k<n) :
    ((univ : Finset (Word n)).filter (fun v =>
       k∈overlaps (List.ofFn v) (List.ofFn v))).card ≤ 2^(n-k) := by
  let proj : Word n → Word (n-k) := fun v j => v ⟨j.val,by have := j.isLt; omega⟩
  let T := (univ : Finset (Word n)).filter (fun v => k∈overlaps (List.ofFn v) (List.ofFn v))
  have hi : (↑T : Set (Word n)).InjOn proj := by
    intro v hv w hw h
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    have he : ∀ a, ∀ ha : a<n, v ⟨a,ha⟩ = w ⟨a,ha⟩ := by
      intro a
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro ha
        by_cases hlow : a<n-k
        · exact congrFun h ⟨a,hlow⟩
        · let j := a-(n-k)
          have hj : j<k := by dsimp [j]; omega
          have hja : j<a := by dsimp [j]; omega
          have heq : n-k+j=a := by dsimp [j]; omega
          have hb := overlap_letter v v hv' j hj
          have hb' := overlap_letter w w hw' j hj
          simpa only [heq] using (hb.trans ((ih j hja (by omega)).trans hb'.symm))
    exact funext (fun a => he a a.isLt)
  have := Finset.card_le_card_of_injOn proj (t:=univ) (fun _ _ => mem_univ _) hi
  simpa [T] using this

theorem cross_overlap_count (m l k : ℕ) (hk : k≤l) :
    ((univ : Finset (Word m × Word l)).filter (fun z =>
      k∈overlaps (List.ofFn z.1) (List.ofFn z.2))).card ≤ 2^m*2^(l-k) := by
  let proj : Word m × Word l → Word m × Word (l-k) := fun z =>
    (z.1,fun j => z.2 ⟨k+j.val,by have := j.isLt; omega⟩)
  let T := (univ : Finset (Word m × Word l)).filter (fun z =>
    k∈overlaps (List.ofFn z.1) (List.ofFn z.2))
  have hi : (↑T : Set (Word m × Word l)).InjOn proj := by
    rintro ⟨v,w⟩ hv ⟨v',w'⟩ hw h
    have hv' := (Finset.mem_filter.mp hv).2
    have hw' := (Finset.mem_filter.mp hw).2
    have hfirst : v=v' := congrArg Prod.fst h
    subst v'
    apply congrArg (fun y : Word l => (v,y))
    funext a
    by_cases ha : a.val<k
    · exact (overlap_letter v w hv' a ha).symm.trans (overlap_letter v w' hw' a ha)
    · have heq : k+(a.val-k)=a.val := by omega
      have he := congrFun (congrArg Prod.snd h) ⟨a.val-k,by have := a.isLt; omega⟩
      simpa [proj,heq] using he
  have := Finset.card_le_card_of_injOn proj (t:=univ) (fun _ _ => mem_univ _) hi
  simpa [T] using this

#print axioms self_overlap_count
#print axioms cross_overlap_count
private def selfAt (n k : ℕ) : Finset (Word n) :=
  univ.filter (fun v => k∈(overlaps (List.ofFn v) (List.ofFn v)).erase n)

private def crossAt (m l k : ℕ) : Finset (Word m × Word l) :=
  univ.filter (fun z => k∈overlaps (List.ofFn z.1) (List.ofFn z.2))

private def revCrossAt (m l k : ℕ) : Finset (Word m × Word l) :=
  univ.filter (fun z => k∈overlaps (List.ofFn z.2) (List.ofFn z.1))

private theorem overlap_le {x y : List Bool} {k : ℕ} (hk : k∈overlaps x y) :
    k≤x.length ∧ k≤y.length := le_min_iff.mp (mem_Icc.mp (mem_filter.mp hk).1).2

private theorem selfAt_bound (n k : ℕ) : (selfAt n k).card ≤ 2^(n-k) := by
  by_cases hk : k<n
  · apply le_trans _ (self_overlap_count n k hk)
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase (mem_filter.mp hx).2⟩
  · have hz : selfAt n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hne,hmem⟩ := mem_erase.mp (mem_filter.mp hx).2
      have hl := (overlap_le hmem).1
      simp only [List.length_ofFn] at hl
      omega
    simp [hz]

private theorem crossAt_bound (m l k : ℕ) : (crossAt m l k).card ≤ 2^m*2^(l-k) := by
  by_cases hk : k≤l
  · exact cross_overlap_count m l k hk
  · have hz : crossAt m l k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      apply hk
      simpa using (overlap_le (mem_filter.mp hz).2).2
    simp [hz]

private theorem revCrossAt_bound (m l k : ℕ) : (revCrossAt m l k).card ≤ 2^l*2^(m-k) := by
  apply le_trans _ (crossAt_bound l m k)
  apply le_of_eq
  apply card_equiv (Equiv.prodComm _ _)
  intro z
  simp [revCrossAt,crossAt]

private def badAt (m l k : ℕ) : Finset (Word m × Word l) :=
  (((selfAt m k ×ˢ univ) ∪ (univ ×ˢ selfAt l k)) ∪ crossAt m l k) ∪ revCrossAt m l k

private theorem badAt_bound (m l K k : ℕ) (hm : K≤m) (hl : K≤l) (hk : K≤k) :
    (badAt m l k).card ≤ 4*2^(m+l-K) := by
  have h1 : (selfAt m k ×ˢ (univ:Finset (Word l))).card ≤ 2^(m+l-K) := by
    simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    calc
      _ ≤ 2^(m-k)*2^l := Nat.mul_le_mul_right _ (selfAt_bound m k)
      _ = 2^(m-k+l) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : ((univ:Finset (Word m)) ×ˢ selfAt l k).card ≤ 2^(m+l-K) := by
    simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    calc
      _ ≤ 2^m*2^(l-k) := Nat.mul_le_mul_left _ (selfAt_bound l k)
      _ = 2^(m+(l-k)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 := crossAt_bound m l k
  have h4 := revCrossAt_bound m l k
  rw [← pow_add] at h3 h4
  have h3' := h3.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+(l-k) ≤ m+l-K))
  have h4' := h4.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : l+(m-k) ≤ m+l-K))
  unfold badAt
  apply (card_union_le ..).trans
  have hthird := card_union_le ((selfAt m k ×ˢ (univ:Finset (Word l))) ∪ (univ ×ˢ selfAt l k)) (crossAt m l k)
  have htwo := card_union_le (selfAt m k ×ˢ (univ:Finset (Word l))) (univ ×ˢ selfAt l k)
  omega

open Classical in
/-- Uniform word pairs with a long overlap have exponentially small density when
K is any positive fraction of the shorter length. -/
theorem bad_pair_count (m l K : ℕ) (hm : K≤m) (hl : K≤l) :
    ((univ : Finset (Word m × Word l)).filter (fun z : Word m × Word l =>
      ¬Short K (List.ofFn z.1) (List.ofFn z.2))).card ≤ (m+l+1)*(4*2^(m+l-K)) := by
  classical
  let S := (Icc (K+1) (m+l)).biUnion (badAt m l)
  have hinc : ((univ : Finset (Word m × Word l)).filter (fun z : Word m × Word l =>
      ¬Short K (List.ofFn z.1) (List.ofFn z.2))) ⊆ S := by
    intro z hz
    have h := (mem_filter.mp hz).2
    change z ∈ (Icc (K+1) (m+l)).biUnion (badAt m l)
    apply mem_biUnion.mpr
    unfold Short at h
    simp only [not_and_or, not_forall, not_le] at h
    rcases h with h | h | h | h
    · obtain ⟨k,hk,ht⟩ := h
      have hu := (overlap_le (mem_of_mem_erase hk)).1
      simp only [List.length_ofFn] at hu hk
      exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by
        simp only [badAt,selfAt,mem_union,mem_product,mem_filter,mem_univ,true_and,and_true]
        exact Or.inl (Or.inl (Or.inl hk))⟩
    · obtain ⟨k,hk,ht⟩ := h
      have hu := (overlap_le (mem_of_mem_erase hk)).1
      simp only [List.length_ofFn] at hu hk
      exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by
        simp only [badAt,selfAt,mem_union,mem_product,mem_filter,mem_univ,true_and,and_true]
        exact Or.inl (Or.inl (Or.inr hk))⟩
    · obtain ⟨k,hk,ht⟩ := h
      have hu := (overlap_le hk).1
      simp only [List.length_ofFn] at hu
      exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by simp [badAt,crossAt,hk]⟩
    · obtain ⟨k,hk,ht⟩ := h
      have hu := (overlap_le hk).1
      simp only [List.length_ofFn] at hu
      exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by simp [badAt,revCrossAt,hk]⟩
  apply (Finset.card_le_card hinc).trans
  have h0 : S.card ≤ ∑ k ∈ Icc (K+1) (m+l), (badAt m l k).card := Finset.card_biUnion_le
  apply h0.trans
  calc
    _ ≤ (Icc (K+1) (m+l)).card • (4*2^(m+l-K)) := sum_le_card_nsmul _ _ _ (fun k hk =>
      badAt_bound m l K k hm hl (by have := (mem_Icc.mp hk).1; omega))
    _ ≤ _ := by rw [Nat.card_Icc,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

#print axioms bad_pair_count

/-- All pairs with any proper directed match past the cutoff. This version uses the
actual word length to bound the number of tests in the union. -/
noncomputable def longPairs (n K : ℕ) : Finset (Word n × Word n) :=
  (Icc (K+1) (n-1)).biUnion (badAt n n)

theorem longPairs_card (n K : ℕ) (h : K ≤ n) :
    (longPairs n K).card ≤ n * (4*2^(2*n-K)) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ (Icc (K+1) (n-1)).card • (4*2^(2*n-K)) := sum_le_card_nsmul _ _ _ (fun k hk => by
      simpa only [two_mul] using badAt_bound n n K k h h (by have := (mem_Icc.mp hk).1; omega))
    _ ≤ _ := by
      rw [Nat.card_Icc,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (show n-1+1-(K+1)≤n by omega)

theorem enter_longPairs {n K k : ℕ} {z : Word n × Word n} (hk : K<k) (hk' : k<n)
    (ho : (List.ofFn z.1).drop (n-k) = (List.ofFn z.1).take k ∨
          (List.ofFn z.1).drop (n-k) = (List.ofFn z.2).take k ∨
          (List.ofFn z.2).drop (n-k) = (List.ofFn z.1).take k ∨
          (List.ofFn z.2).drop (n-k) = (List.ofFn z.2).take k) : z ∈ longPairs n K := by
  apply mem_biUnion.mpr
  refine ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  simp only [badAt,selfAt,crossAt,revCrossAt,overlaps,mem_union,mem_product,mem_filter,
    mem_univ,true_and,and_true,mem_erase,mem_Icc,List.length_ofFn,min_self]
  rcases ho with h|h|h|h <;> simp_all <;> omega

end GlobalARB.PenneyWindow
