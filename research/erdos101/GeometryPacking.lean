import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Geometric packing by disjoint anchor pairs

The generation hypothesis and the load bound below are taken from the
Erdős 101 critical-anchor work in upstream PR 44044. Its load argument
also credits the earlier grid reduction in PR 41081. The packing injection
and its regularity consequence are stated here independently.
-/

namespace Erdos101.FiveAnchor.Geometry
open EuclideanGeometry
open scoped Classical

abbrev PlaneLine := AffineSubspace ℝ ℝ²

/-- Distinct lines spanned by unordered anchor pairs. -/
noncomputable def secants (B : Finset ℝ²) : Finset PlaneLine :=
  (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))

noncomputable def load (U : Finset ℝ²) (L : PlaneLine) : ℕ :=
  (U.filter (fun p => p ∈ L)).card

/-- The anchor-generation condition of the parent reduction R3.H2. -/
def Generated (T B : Finset ℝ²) : Prop :=
  ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

private lemma load_le_two {T B : Finset ℝ²} (sub : B ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) {L : PlaneLine} (hL : L ∈ secants B) :
    load (T \ B) L ≤ 2 := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hAB, htwo⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htwo
  simp only [Finset.coe_insert, Finset.coe_singleton]
  let X := (T \ B).filter (fun p => p ∈ line[ℝ,a,b])
  change X.card ≤ 2
  have sep : Disjoint ({a,b} : Finset ℝ²) X := Finset.disjoint_left.mpr fun p hp hx =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (hAB hp)
  by_contra! large
  have five : 5 ≤ (({a,b} : Finset ℝ²) ∪ X).card := by
    rw [Finset.card_union_of_disjoint sep, Finset.card_pair hab]
    omega
  obtain ⟨W, hW, size⟩ := Finset.exists_subset_card_eq five
  apply cap (W : Set ℝ²) _ W.finite_toSet (by simpa using size)
  · have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    apply col.subset
    intro p hp
    rcases Finset.mem_union.mp (hW hp) with hp | hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
    · exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rcases Finset.mem_union.mp (hW hp) with hp | hp
    · exact sub (hAB hp)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1

private noncomputable abbrev edgeLine (A : Finset ℝ²) := affineSpan ℝ (A : Set ℝ²)

private lemma same_pair_line {A : Finset ℝ²} (sz : A.card = 2) {p q : ℝ²}
    (hp : p ∈ edgeLine A) (hq : q ∈ edgeLine A) (ne : p ≠ q) :
    line[ℝ,p,q] = edgeLine A := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp sz
  simp only [edgeLine, Finset.coe_insert, Finset.coe_singleton] at *
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq ne

/-- The chosen witnesses of all nonanchors form a simple graph of maximum degree two
on the anchor pairs. Each graph edge joins disjoint anchor pairs and encodes exactly
one geometric point. -/
theorem kneser_packing {T B : Finset ℝ²} (sub : B ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (gen : Generated T B) :
    ∃ E : ℝ² → Finset (Finset ℝ²), Set.InjOn E (↑(T \ B) : Set ℝ²) ∧
      (∀ p ∈ T \ B, (E p).card = 2 ∧ E p ⊆ B.powersetCard 2 ∧
        (∀ A ∈ E p, p ∈ affineSpan ℝ (A : Set ℝ²)) ∧
        ∀ A ∈ E p, ∀ D ∈ E p, A ≠ D → Disjoint A D) ∧
      ∀ A ∈ B.powersetCard 2, ((T \ B).filter (fun p => A ∈ E p)).card ≤ 2 := by
  classical
  have chooseEdge (p : ℝ²) : ∃ F : Finset (Finset ℝ²), p ∈ T \ B →
      F.card = 2 ∧ F ⊆ B.powersetCard 2 ∧ (∀ A ∈ F, p ∈ edgeLine A) ∧
      ∀ A ∈ F, ∀ D ∈ F, A ≠ D → edgeLine A ≠ edgeLine D := by
    by_cases hp : p ∈ T \ B
    · obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,h₁,h₂⟩ := (gen p ht).resolve_left hn
      let A : Finset ℝ² := {a,b}
      let D : Finset ℝ² := {c,d}
      have hA : A ∈ B.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,Finset.card_pair hab⟩
      have hD : D ∈ B.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr hd⟩,Finset.card_pair hcd⟩
      have hne' : edgeLine A ≠ edgeLine D := by simpa [edgeLine,A,D] using hne
      have hneq : A ≠ D := fun eq => hne' (congrArg edgeLine eq)
      have hpa : p ∈ edgeLine A := by simpa [edgeLine,A] using h₁
      have hpd : p ∈ edgeLine D := by simpa [edgeLine,D] using h₂
      refine ⟨{A,D},fun _ => ⟨Finset.card_pair hneq,
        Finset.insert_subset_iff.mpr ⟨hA,Finset.singleton_subset_iff.mpr hD⟩,?_,?_⟩⟩
      · simp [hpa,hpd]
      · intro X hX Y hY n
        simp only [Finset.mem_insert,Finset.mem_singleton] at hX hY
        rcases hX with rfl|rfl <;> rcases hY with rfl|rfl <;> first | exact hne' | exact hne'.symm | exact (n rfl).elim
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose E good using chooseEdge
  refine ⟨E,?_,?_,?_⟩
  · intro p hp q hq hEq
    by_contra hne
    obtain ⟨sz,subP,inc,dist⟩ := good p hp
    obtain ⟨A,hA,D,hD,hAD⟩ := Finset.one_lt_card.mp (by omega : 1 < (E p).card)
    have both (X) (hX : X ∈ E p) : line[ℝ,p,q] = edgeLine X :=
      same_pair_line (Finset.mem_powersetCard.mp (subP hX)).2 (inc X hX)
        ((good q hq).2.2.1 X (hEq ▸ hX)) hne
    exact dist A hA D hD hAD ((both A hA).symm.trans (both D hD))
  · intro p hp
    obtain ⟨sz,subP,inc,dist⟩ := good p hp
    refine ⟨sz,subP,inc,?_⟩
    intro A hA D hD ne
    apply Finset.disjoint_left.mpr
    intro x hxA hxD
    have ne' : p ≠ x := fun e => (Finset.mem_sdiff.mp hp).2
      (e ▸ (Finset.mem_powersetCard.mp (subP hA)).1 hxA)
    have both (X) (hX : X ∈ E p) (hx : x ∈ X) : line[ℝ,p,x] = edgeLine X :=
      same_pair_line (Finset.mem_powersetCard.mp (subP hX)).2 (inc X hX)
        (subset_affineSpan ℝ (↑X : Set ℝ²) hx) ne'
    exact dist A hA D hD ne ((both A hA hxA).symm.trans (both D hD hxD))
  · intro A hA
    have capA := load_le_two sub cap (L := edgeLine A) (Finset.mem_image_of_mem _ hA)
    apply le_trans (Finset.card_le_card (t := (T \ B).filter (fun p => p ∈ edgeLine A)) ?_) capA
    intro p hp
    obtain ⟨hu,hA'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hu,(good p hu).2.2.1 A hA'⟩

/-- Every chosen witness graph is a spanning 2-factor when the geometric capacity is attained. -/
theorem packing_regular {α β : Type*} [DecidableEq β] (U : Finset α) (V : Finset β)
    (E : α → Finset β) (hcard : U.card = V.card)
    (hE : ∀ p ∈ U, (E p).card = 2 ∧ E p ⊆ V)
    (hcap : ∀ v ∈ V, (U.filter fun p => v ∈ E p).card ≤ 2) :
    ∀ v ∈ V, (U.filter fun p => v ∈ E p).card = 2 := by
  classical
  let deg (v : β) := (U.filter fun p => v ∈ E p).card
  have hf (p : α) (hp : p ∈ U) : V.filter (fun v => v ∈ E p) = E p := by
    ext v
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hv => (hE p hp).2 hv)
  have count : (∑ v ∈ V, deg v) = 2*V.card := calc
    _ = ∑ p ∈ U, (V.filter fun v => v ∈ E p).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p v => v ∈ E p)).symm
    _ = ∑ _p ∈ U, 2 := Finset.sum_congr rfl (fun p hp => by rw [hf p hp,(hE p hp).1])
    _ = 2*V.card := by simp [hcard,mul_comm]
  have z : (∑ v ∈ V, (2-deg v)) = 0 := by
    have total : (∑ v ∈ V, (2-deg v)) + (∑ v ∈ V, deg v) = 2*V.card := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _v ∈ V, 2 := Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hcap v hv)
        _ = _ := by simp [mul_comm]
    omega
  intro v hv
  have hzero := Finset.sum_eq_zero_iff.mp z v hv
  have hbound := hcap v hv
  change deg v = 2
  change deg v ≤ 2 at hbound
  omega

end Erdos101.FiveAnchor.Geometry
#print axioms Erdos101.FiveAnchor.Geometry.kneser_packing
#print axioms Erdos101.FiveAnchor.Geometry.packing_regular
