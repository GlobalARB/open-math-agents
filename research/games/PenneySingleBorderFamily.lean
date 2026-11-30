import research.games.PenneySingleBorderProbability
open WordRace List Finset
open scoped unitInterval

namespace Penney.SingleBorderFamily
abbrev W (n : ℕ) := Fin n → Bool
def word {n : ℕ} (x : W n) : Word := List.ofFn x
@[simp] theorem word_len {n : ℕ} (x : W n) : (word x).length=n := List.length_ofFn

def P : Word := [false,false,true,false,true,true]
def Q : Word := [false,false,true,true,false,true]

def overlap (j : ℕ) (a b : Word) : Prop := a.drop (a.length-j)=b.take j
instance (j a b) : Decidable (overlap j a b) := by unfold overlap; infer_instance

def marked (x m : Word) : Prop := x.take 6=m ∧ x.drop (x.length-6)=m
instance (x m) : Decidable (marked x m) := by unfold marked; infer_instance

def markers (x y : Word) : Prop := marked x P ∧ marked y Q
instance (x y) : Decidable (markers x y) := by unfold markers; infer_instance

def allowed (j : ℕ) (x y : Word) : Prop :=
  (j=6 ∨ ¬overlap j x x) ∧ (j=6 ∨ ¬overlap j y y) ∧ ¬overlap j x y ∧ ¬overlap j y x
instance (j x y) : Decidable (allowed j x y) := by unfold allowed; infer_instance

def cutoff (n K : ℕ) (x y : Word) : Prop :=
  ∀ j : Fin n, 0<j.val → j.val≤K → allowed j.val x y
instance (n K x y) : Decidable (cutoff n K x y) := by unfold cutoff; infer_instance

def familyAt (n K : ℕ) : Finset (W n × W n) :=
  univ.filter fun z => (word z.1).count true=(word z.2).count true ∧
    markers (word z.1) (word z.2) ∧ cutoff n K (word z.1) (word z.2)

def family (n : ℕ) := familyAt n n

theorem mem_familyAt {n K : ℕ} {z : W n × W n} :
    z∈familyAt n K ↔ (word z.1).count true=(word z.2).count true ∧
       markers (word z.1) (word z.2) ∧ cutoff n K (word z.1) (word z.2) := by
  simp [familyAt]

theorem familyAt_antitone (n : ℕ) : Antitone (familyAt n) := by
  intro a b hab z hz
  obtain ⟨bal,m,c⟩ := mem_familyAt.mp hz
  exact mem_familyAt.mpr ⟨bal,m,fun j hj hja => c j hj (hja.trans hab)⟩

theorem family_subset_familyAt (n K : ℕ) : family n ⊆ familyAt n K := by
  intro z hz
  obtain ⟨bal,m,c⟩ := mem_familyAt.mp hz
  exact mem_familyAt.mpr ⟨bal,m,fun j hj _ => c j hj j.isLt.le⟩

theorem missing_overlap {n K : ℕ} {z : W n × W n} (hz : z∈familyAt n K)
    (missing : z∉family n) : ∃ j, K<j ∧ j<n ∧
      (overlap j (word z.1) (word z.1) ∨ overlap j (word z.2) (word z.2) ∨
       overlap j (word z.1) (word z.2) ∨ overlap j (word z.2) (word z.1)) := by
  obtain ⟨bal,m,ok⟩ := mem_familyAt.mp hz
  have bad : ¬cutoff n n (word z.1) (word z.2) := fun h => missing (mem_familyAt.mpr ⟨bal,m,h⟩)
  unfold cutoff at bad
  push Not at bad
  obtain ⟨j,pos,_,bad⟩ := bad
  refine ⟨j,by by_contra! le; exact bad (ok j pos le),j.isLt,?_⟩
  unfold allowed at bad
  tauto

theorem overlap_of_word {s x y : Word} (hs : s <:+ x) (hp : s <+: y) :
    overlap s.length x y :=
  (List.suffix_iff_eq_drop.mp hs).symm.trans (List.prefix_iff_eq_take.mp hp)

theorem marked_prefix {x b : Word} (h : marked x b) : b <+: x :=
  h.1 ▸ List.take_prefix 6 x
theorem marked_suffix {x b : Word} (h : marked x b) : b <:+ x :=
  h.2 ▸ List.drop_suffix (x.length-6) x

theorem has_border {x y b : Word} (m : marked x b) (len : b.length=6)
    (large : 6<x.length)
    (self : ∀ j, 0<j → j<x.length → overlap j x x → j=6)
    (cross : ∀ j, 0<j → j<x.length → ¬overlap j y x) :
    SingleBorder x y b := by
  refine ⟨marked_prefix m,marked_suffix m,by omega,by omega,?_,?_⟩
  · intro z pos small h
    have eq := self _ pos small (overlap_of_word h.2 h.1)
    rw [List.prefix_iff_eq_take.mp h.1,eq,m.1]
  · intro z pos small hp hs
    exact cross z.length pos small (overlap_of_word hs hp)

theorem member_singleBorders {n : ℕ} {z : W n × W n} (hn : 6<n) (h : z∈family n) :
    SingleBorder (word z.1) (word z.2) P ∧ SingleBorder (word z.2) (word z.1) Q := by
  obtain ⟨_,⟨mx,my⟩,ok⟩ := mem_familyAt.mp h
  have good (j : ℕ) (pos : 0<j) (small : j<n) :=
    ok ⟨j,small⟩ pos small.le
  constructor
  · apply has_border mx (by decide) (by simpa using hn)
    · intro j pos small ov
      rcases (good j pos (by simpa using small)).1 with e|block
      · exact e
      · exact False.elim (block ov)
    · intro j pos small; exact (good j pos (by simpa using small)).2.2.2
  · apply has_border my (by decide) (by simpa using hn)
    · intro j pos small ov
      rcases (good j pos (by simpa using small)).2.1 with e|block
      · exact e
      · exact False.elim (block ov)
    · intro j pos small; exact (good j pos (by simpa using small)).2.2.1

theorem member_win_half {n : ℕ} {z : W n × W n} (hn : 6<n) (h : z∈family n)
    (p : unitInterval) (hp : 0<(p:ℝ)) (hp' : (p:ℝ)<1) :
    Penney.Q24.Race.win p (WordRace.ones (word z.1)) (WordRace.ones (word z.2))=1/2 := by
  obtain ⟨hx,hy⟩ := member_singleBorders hn h
  exact WordRace.win_half hx hy (by simp) (mem_familyAt.mp h).1
    (by decide) (by decide) p hp hp'

theorem member_outside {n : ℕ} {z : W n × W n} (hn : 12≤n) (h : z∈family n) :
    ¬PropertyR (word z.1) (word z.2) ∧
    ¬∃ a d : Word, word z.1=a++d ∧ word z.2=d++a := by
  obtain ⟨hx,hy⟩ := member_singleBorders (by omega) h
  exact outside_swapping_classes hx hy (by simp) (by decide)
    (by simpa [P] using hn) (by decide)

def marker (s : Bool) : Word := if s then Q else P

theorem marker_certificate : ∀ s t : Bool, ∀ j : Fin 6, 0<j.val →
    ¬overlap j.val (marker s) (marker t) := by decide +kernel

theorem marked_match_small {x y : Word} {s t : Bool} (hs : marked x (marker s))
    (ht : marked y (marker t)) {j : ℕ} (pos : 0<j) (small : j<12)
    (jl : j≤y.length) (match' : overlap j x y) : j=6 ∧ marker s=marker t := by
  let a := marker s
  let b := marker t
  have alen : a.length=6 := by cases s <;> rfl
  have blen : b.length=6 := by cases t <;> rfl
  let z := y.take j
  have zlen : z.length=j := by simp [z,Nat.min_eq_left jl]
  have sz : z <:+ x := by
    change y.take j <:+ x
    unfold overlap at match'
    rw [← match']
    exact List.drop_suffix _ _
  have pz : z <+: y := List.take_prefix _ _
  have ax : a <:+ x := marked_suffix hs
  have by' : b <+: y := marked_prefix ht
  by_cases sl : j≤6
  · have za := List.suffix_of_suffix_length_le sz ax (by omega)
    have zb := List.prefix_of_prefix_length_le pz by' (by omega)
    by_cases ej : j=6
    · exact ⟨ej,(za.eq_of_length (by omega)).symm.trans (zb.eq_of_length (by omega))⟩
    · have ov := overlap_of_word za zb
      rw [zlen] at ov
      exact False.elim (marker_certificate s t ⟨j,by omega⟩ pos ov)
  · have az := List.suffix_of_suffix_length_le ax sz (by omega)
    have bz := List.prefix_of_prefix_length_le by' pz (by omega)
    obtain ⟨r,eq⟩ := az
    have er := congrArg List.length eq
    simp only [List.length_append] at er
    have pre := bz.drop r.length
    rw [← eq,List.drop_left] at pre
    have suf : b.drop r.length <:+ b := List.drop_suffix _ _
    have ov := overlap_of_word suf pre
    have hlen : (b.drop r.length).length=b.length-r.length := List.length_drop
    have lo : 0<(b.drop r.length).length := by omega
    have hi : (b.drop r.length).length<6 := by omega
    exact False.elim (marker_certificate t s ⟨_,hi⟩ lo ov)

theorem markers_small {x y : Word} (m : markers x y) {j : ℕ} (pos : 0<j)
    (small : j<12) (leX : j≤x.length) (leY : j≤y.length) : allowed j x y := by
  have xp : marked x (marker false) := m.1
  have yq : marked y (marker true) := m.2
  refine ⟨?_,?_,?_,?_⟩
  · by_cases e : j=6
    · exact Or.inl e
    · exact Or.inr (fun h => e (marked_match_small xp xp pos small leX h).1)
  · by_cases e : j=6
    · exact Or.inl e
    · exact Or.inr (fun h => e (marked_match_small yq yq pos small leY h).1)
  · intro h
    exact (by decide : marker false≠marker true) (marked_match_small xp yq pos small leY h).2
  · intro h
    exact (by decide : marker true≠marker false) (marked_match_small yq xp pos small leX h).2

def examplePair : W 12 × W 12 := (fun i => (P++P)[i.val]!,fun i => (Q++Q)[i.val]!)

set_option maxRecDepth 100000 in
theorem example_member : examplePair∈family 12 := by
  apply mem_familyAt.mpr
  decide +kernel

#print axioms member_win_half
#print axioms markers_small
#print axioms example_member
end Penney.SingleBorderFamily
