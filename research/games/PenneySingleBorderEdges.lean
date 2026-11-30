import research.games.PenneySingleBorderFamily
import research.games.PenneyBoundaryFibers
import research.games.PenneyMarkerEdges

open Finset WordRace
namespace Penney.SingleBorderFamily
open Penney.BoundaryFibers (encode Edges)
open Penney.Q27MarkerCount (edgemark edgeMatch allowedEdges)

def pBits : W 6 := fun i => P[i.val]!
def qBits : W 6 := fun i => Q[i.val]!
@[simp] theorem pBits_word : List.ofFn pBits=P := by decide +kernel
@[simp] theorem qBits_word : List.ofFn qBits=Q := by decide +kernel

theorem encoded_take {K t j : ℕ} (e : W K × W K) (u : W t) (hj : j≤K) :
    (word (encode K t (e,u))).take j=(List.ofFn e.1).take j := by
  rcases e with ⟨l,r⟩
  simp only [word,BoundaryFibers.encoding,List.append_assoc]
  exact List.take_append_of_le_length (by simpa using hj)

theorem encoded_drop {K t j : ℕ} (e : W K × W K) (u : W t) (hj : j≤K) :
    (word (encode K t (e,u))).drop (K+(t+K)-j)=(List.ofFn e.2).drop (K-j) := by
  rcases e with ⟨l,r⟩
  simp only [word,BoundaryFibers.encoding]
  simpa only [List.length_append,List.length_ofFn,
    show K+(t+K)-j=K+t+(K-j) by omega] using
      (List.drop_length_add_append (l₁:=List.ofFn l ++ List.ofFn u) (l₂:=List.ofFn r) (K-j))

theorem encoded_overlap {K t j : ℕ} (x y : W K × W K) (u v : W t) (hj : j≤K) :
    overlap j (word (encode K t (x,u))) (word (encode K t (y,v))) ↔ edgeMatch j x y := by
  simp only [overlap,word_len,encoded_drop x u hj,encoded_take y v hj,edgeMatch]

theorem encoded_markers {K t : ℕ} (k6 : 6≤K) (e : Edges K) (z : W t × W t) :
    markers (word (encode K t (e.1,z.1))) (word (encode K t (e.2,z.2))) ↔
    edgemark pBits e.1 ∧ edgemark qBits e.2 := by
  simp only [markers,marked,word_len,encoded_take _ _ k6,encoded_drop _ _ k6,
    edgemark,pBits_word,qBits_word]

/-- Once the four fixed markers are imposed, the short tests impose no further
restriction. This uses the actual end of the source and start of the target. -/
theorem edge_markers_small {K j : ℕ} (k6 : 6≤K) (e : Edges K)
    (left : edgemark pBits e.1) (right : edgemark qBits e.2)
    (pos : 0<j) (small : j<12) (hj : j≤K) :
    (j=6 ∨ ¬edgeMatch j e.1 e.1) ∧ (j=6 ∨ ¬edgeMatch j e.2 e.2) ∧
    ¬edgeMatch j e.1 e.2 ∧ ¬edgeMatch j e.2 e.1 := by
  let v : W 0 := fun i => Fin.elim0 i
  have m := (encoded_markers k6 e (v,v)).mpr ⟨left,right⟩
  have h := markers_small m pos small (by simp; omega) (by simp; omega)
  simpa only [allowed,encoded_overlap _ _ _ _ hj] using h

def encodedPair {K t : ℕ} (e : Edges K) (z : W t × W t) : W (K+(t+K)) × W (K+(t+K)) :=
  (encode K t (e.1,z.1),encode K t (e.2,z.2))

theorem encoded_familyAt {K t : ℕ} (k6 : 6≤K) (e : Edges K) (z : W t × W t) :
    encodedPair e z ∈ familyAt (K+(t+K)) K ↔
      BoundaryFibers.ones (encode K t (e.1,z.1))=BoundaryFibers.ones (encode K t (e.2,z.2)) ∧
      e ∈ allowedEdges K pBits qBits := by
  classical
  rw [mem_familyAt]
  simp only [encodedPair,encoded_markers k6 e z,allowedEdges,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨balance,⟨markx,marky⟩,checks⟩
    refine ⟨balance,markx,marky,?_⟩
    intro j big hj
    have jo : 0<j := by omega
    have ji : j<K+(t+K) := by omega
    have a := checks ⟨j,ji⟩ jo hj
    have neq : j≠6 := by omega
    simpa only [allowed,neq,false_or,encoded_overlap _ _ _ _ hj] using a
  · rintro ⟨balance,markx,marky,checks⟩
    refine ⟨balance,⟨markx,marky⟩,?_⟩
    intro j pos hj
    by_cases small : j.val<12
    · simpa only [allowed,encoded_overlap _ _ _ _ hj] using
        edge_markers_small k6 e markx marky pos small hj
    · have large := checks j.val (by omega) hj
      have neq : j.val≠6 := by omega
      simpa only [allowed,neq,false_or,encoded_overlap _ _ _ _ hj] using large

#print axioms encoded_familyAt
end Penney.SingleBorderFamily
