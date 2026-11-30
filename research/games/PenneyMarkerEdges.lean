import research.games.PenneyMarkerCount
namespace Penney.Q27MarkerCount
open Finset GlobalARB.PenneyBoundaries
noncomputable section
open scoped Classical
abbrev Edge (K : ℕ) := W K × W K
abbrev FourEdges (K : ℕ) := Edge K × Edge K

def joined {K} (x : Edge K) : W (K+K) := Fin.append x.1 x.2

def edgemark {K B} (P : W B) (x : Edge K) : Prop :=
  (List.ofFn x.1).take B=List.ofFn P ∧ (List.ofFn x.2).drop (K-B)=List.ofFn P

def edgeMatch {K} (j : ℕ) (x y : Edge K) : Prop :=
  (List.ofFn x.2).drop (K-j)=(List.ofFn y.1).take j

theorem join_take {K j} (x : Edge K) (hj : j≤K) :
    (List.ofFn (joined x)).take j = (List.ofFn x.1).take j := by
  unfold joined
  rw [List.ofFn_fin_append,List.take_append_of_le_length (by simpa)]

theorem join_drop {K j} (x : Edge K) (hj : j≤K) :
    (List.ofFn (joined x)).drop ((K+K)-j)=(List.ofFn x.2).drop (K-j) := by
  unfold joined
  rw [List.ofFn_fin_append]
  simpa only [List.length_ofFn,show K+K-j=K+(K-j) by omega] using
    (List.drop_length_add_append (l₁:=List.ofFn x.1) (l₂:=List.ofFn x.2) (K-j))

theorem join_overlap {K j} (x y : Edge K) (hj : j≤K) :
    overlap j (List.ofFn (joined x)) (List.ofFn (joined y)) ↔ edgeMatch j x y := by
  simp only [overlap,List.length_ofFn,join_drop x hj,join_take y hj,edgeMatch]

/-- The event on four literal K-bit words sampled independently and uniformly.
First and third words are the left edges, second and fourth the right edges. -/
def allowedEdges {B} (K : ℕ) (P Q : W B) : Finset (FourEdges K) :=
  univ.filter (fun e => edgemark P e.1 ∧ edgemark Q e.2 ∧
    ∀ j, 2*B≤j → j≤K → ¬edgeMatch j e.1 e.1 ∧ ¬edgeMatch j e.2 e.2 ∧
      ¬edgeMatch j e.1 e.2 ∧ ¬edgeMatch j e.2 e.1)

private def fromPool {B K} {P Q : W B} (z : Pool K P Q) : FourEdges K :=
  ((Fin.appendEquiv K K).symm z.1.1,(Fin.appendEquiv K K).symm z.2.1)

private theorem join_fromPool {B K} {P Q : W B} (z : Pool K P Q) :
    joined (fromPool z).1=z.1.1 ∧ joined (fromPool z).2=z.2.1 :=
  ⟨(Fin.appendEquiv K K).apply_symm_apply _,(Fin.appendEquiv K K).apply_symm_apply _⟩

private theorem edgemark_iff {B K} (hB : B≤K) (P : W B) (e : Edge K) :
    edgemark P e ↔ (List.ofFn (joined e)).take B=List.ofFn P ∧
      (List.ofFn (joined e)).drop (K+K-B)=List.ofFn P := by
  rw [join_take e hB,join_drop e hB]
  rfl

theorem allowedEdges_card {B K} (hB : B≤K) (P Q : W B) :
    (allowedEdges K P Q).card = (good K P Q).card := by
  classical
  let f : (↑(good K P Q) : Type) → (↑(allowedEdges K P Q) : Type) := fun z =>
    ⟨fromPool z.1,by
      have hh := (good_iff z.1).mp z.2
      have h := join_fromPool z.1
      apply mem_filter.mpr
      refine ⟨mem_univ _,(edgemark_iff hB _ _).mpr (by simpa only [h.1] using z.1.1.2),
        (edgemark_iff hB _ _).mpr (by simpa only [h.2] using z.1.2.2),?_⟩
      intro j hj hK
      simpa only [← join_overlap _ _ hK,h.1,h.2] using hh j hj hK⟩
  have inj : Function.Injective f := by
    intro a b h
    have e : fromPool a.1=fromPool b.1 := congrArg Subtype.val h
    have h1 := congrArg (fun x : FourEdges K => joined x.1) e
    have h2 := congrArg (fun x : FourEdges K => joined x.2) e
    simp only [(join_fromPool a.1).1,(join_fromPool a.1).2,
      (join_fromPool b.1).1,(join_fromPool b.1).2] at h1 h2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  have surj : Function.Surjective f := by
    rintro ⟨e,he⟩
    obtain ⟨h1,h2,hclean⟩ := (mem_filter.mp he).2
    let z : Pool K P Q :=
      (⟨joined e.1,(edgemark_iff hB _ _).mp h1⟩,⟨joined e.2,(edgemark_iff hB _ _).mp h2⟩)
    have hz : z∈good K P Q := by
      apply (good_iff z).mpr
      intro j hj hk
      simpa only [z,join_overlap _ _ hk] using hclean j hj hk
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change ((Fin.appendEquiv K K).symm ((Fin.appendEquiv K K) e.1),
      (Fin.appendEquiv K K).symm ((Fin.appendEquiv K K) e.2))=e
    simp
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

theorem fair_edge_density (K : ℕ) (hK : 12≤K) (P Q : W 6) :
    (1/2:ℝ)^24*(1-4/2048) ≤ ((allowedEdges K P Q).card:ℝ)*(1/2:ℝ)^(4*K) := by
  rw [allowedEdges_card (by omega)]
  exact marker_density K hK P Q

#print axioms fair_edge_density
end
end Penney.Q27MarkerCount
