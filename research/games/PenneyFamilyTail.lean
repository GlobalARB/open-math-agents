import research.games.PenneyBoundaryMatch
import research.games.PenneySingleBorderFamily
import research.games.PenneyWindowFinite
open Finset
open Penney.BoundaryLaw Penney.BoundaryMatch
namespace Penney.FamilyTail
noncomputable section
open SingleBorderFamily

def matchAt {n : ℕ} (j : ℕ) (z : Pair n) : Prop :=
  overlap j (word z.1) (word z.1) ∨ overlap j (word z.1) (word z.2) ∨
  overlap j (word z.2) (word z.1) ∨ overlap j (word z.2) (word z.2)

open Classical in
def middle (n j : ℕ) : Finset (Pair n) := univ.filter (fun z =>
  BoundaryFibers.ones z.1=BoundaryFibers.ones z.2 ∧ matchAt j z)

private theorem mem_middle {n j} (z : Pair n) :
    z ∈ middle n j ↔ BoundaryFibers.ones z.1=BoundaryFibers.ones z.2 ∧ matchAt j z := by
  classical
  unfold middle
  exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

private theorem overlap_at {j t : ℕ} (x y : W j × W j) (a b : W t) :
    overlap j (word (BoundaryFibers.encode j t (x,a))) (word (BoundaryFibers.encode j t (y,b))) ↔
      x.2=y.1 := by
  obtain ⟨l,r⟩ := x
  obtain ⟨L,R⟩ := y
  simp only [word,overlap,BoundaryFibers.encoding,List.length_append,List.length_ofFn]
  rw [show j+t+j-j=j+t by omega]
  have hd : (List.ofFn l ++ List.ofFn a ++ List.ofFn r).drop (j+t)=List.ofFn r := by
    simpa only [List.length_append,List.length_ofFn] using
      (List.drop_left (l₁:=List.ofFn l ++ List.ofFn a) (l₂:=List.ofFn r))
  rw [hd,List.append_assoc,List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  exact List.ofFn_inj

theorem middle_ratio {j n : ℕ} (hn : 4*j≤n) (pos : 0<n) :
    ((middle n j).card:ℝ)/n.centralBinom ≤ 8*(1/2:ℝ)^j := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, n=j+(t+j) := ⟨n-2*j,by omega⟩
  have hsame : middle (j+(t+j)) j=balancedAt (matchingEdges j) t := by
    ext z
    obtain ⟨⟨e,u⟩,rfl⟩ := (splitPair j t).surjective z
    rw [mem_middle]
    simp only [balancedAt,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
    simp only [matchingEdges,mem_filter,mem_univ,true_and]
    apply and_congr_right'
    change matchAt j (BoundaryFibers.encode j t (e.1,u.1),BoundaryFibers.encode j t (e.2,u.2)) ↔ directed e
    simp only [matchAt,directed,overlap_at]
  rw [hsame]
  have hh := moderate_bound hn pos
  unfold boundaryRatio at hh
  rw [show j+(t+j)-2*j=t by omega] at hh
  exact hh

theorem cover (n K : ℕ) :
    familyAt n K \ family n ⊆ (Icc (K+1) (n/4)).biUnion (middle n) ∪
        GlobalARB.PenneyWindow.longPairs n (n/4) := by
  classical
  intro z hz
  obtain ⟨h,hn⟩ := mem_sdiff.mp hz
  obtain ⟨j,hj,hjn,ho⟩ := missing_overlap h hn
  have hit : matchAt j z := by unfold matchAt; tauto
  by_cases hq : j≤n/4
  · apply mem_union_left
    apply mem_biUnion.mpr
    exact ⟨j,mem_Icc.mpr ⟨by omega,hq⟩,mem_filter.mpr ⟨mem_univ _,(mem_familyAt.mp h).1,hit⟩⟩
  · apply mem_union_right
    apply GlobalARB.PenneyWindow.enter_longPairs (by omega : n/4<j) hjn
    simpa only [matchAt,overlap,word,List.length_ofFn] using hit
end
end Penney.FamilyTail
