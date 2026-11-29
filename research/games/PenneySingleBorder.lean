import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
/-!
# First-hit histories for two words with one self-overlap

This file addresses the bijection in Problem 27 of Drexel–Peng–Richey, *Word length,
bias and bijections in Penney's ante*, Electron. J. Combin. 32(4), P4.57 (2025).
For the stated marker conditions it constructs a computable bijection preserving both
length and number of ones, and proves that simple endpoint replacement and cyclic
factor swapping do not apply. The asymptotic enumeration of pattern pairs is separate.
-/

namespace WordRace
open List
abbrev Word := List Bool

def Hit (x y p : Word) : Prop := x <:+ p ∨ y <:+ p
def Avoid (x y p : Word) : Prop := ∀ r, r <+: p → ¬Hit x y r
def Win (x y p : Word) : Prop :=
  ∀ r, r <+: p++x → r.length < (p++x).length → ¬Hit x y r

/-- The one proper nonempty overlap into x is b, coming from x itself. -/
structure Shape (x y u b : Word) : Prop where
  length_eq : x.length = y.length
  splitWord : x=u++b
  borderPrefix : b <+: x
  bpos : 0<b.length
  upos : 0<u.length
  uniqueSelf : ∀ z : Word, z <+: x → 0<z.length → z.length<x.length → z <:+ x → z=b
  noCross : ∀ z : Word, z <+: x → 0<z.length → z.length<x.length → ¬z <:+ y

theorem classify {x y u b p r : Word} (s : Shape x y u b) (ha : Avoid x y p)
    (hr : r <+: p++x) (hlen : r.length < (p++x).length) (hh : Hit x y r) :
    r=p++b ∧ x <:+ r := by
  have hp : p <+: p++x := ⟨x,rfl⟩
  have lt : p.length<r.length := by
    by_contra! e
    exact ha r (prefix_of_prefix_length_le hr hp e) hh
  obtain ⟨z,rfl⟩ := prefix_of_prefix_length_le hp hr lt.le
  have hz : z <+: x := by
    obtain ⟨w,hw⟩ := hr
    exact ⟨w,by simpa [List.append_assoc] using hw⟩
  have zpos : 0<z.length := by simp at lt; omega
  have zsmall : z.length<x.length := by simpa using hlen
  have zh : z <:+ p++z := ⟨p,rfl⟩
  rcases hh with hx | hy
  · have zb := s.uniqueSelf z hz zpos zsmall (suffix_of_suffix_length_le zh hx zsmall.le)
    exact ⟨by rw [zb],hx⟩
  · exact False.elim (s.noCross z hz zpos zsmall
      (suffix_of_suffix_length_le zh hy (s.length_eq ▸ zsmall.le)))

theorem win_avoids {x y u b p : Word} (s : Shape x y u b) (hw : Win x y p) :
    Avoid x y p := by
  have xp : 0<x.length := by rw [s.splitWord,List.length_append]; have := s.bpos; omega
  intro r hr
  exact hw r (hr.trans (show p <+: p++x from ⟨_,rfl⟩)) (by
    have := hr.length_le; simp only [List.length_append]; omega)

theorem shifted {x y u b q : Word} (s : Shape x y u b) (hw : Win x y q) :
    Avoid x y (q++u) ∧ ¬Win x y (q++u) := by
  have hshort : (q++u).length<(q++x).length := by
    rw [s.splitWord]; simp only [List.length_append]; have := s.bpos; omega
  have pref : q++u <+: q++x := ⟨b,by simp [s.splitWord,List.append_assoc]⟩
  refine ⟨fun r hr => hw r (hr.trans pref) (lt_of_le_of_lt hr.length_le hshort),?_⟩
  intro hbad
  have alt : (q++u)++b=q++x := by simp [s.splitWord,List.append_assoc]
  obtain ⟨rest,her⟩ := s.borderPrefix
  have hp : q++x <+: (q++u)++x := ⟨rest,by
    calc (q++x)++rest = ((q++u)++b)++rest := by rw [alt]
         _ = (q++u)++x := by rw [List.append_assoc,her]⟩
  have len : (q++x).length<((q++u)++x).length := by
    simp only [List.length_append]; have := s.upos; omega
  exact hbad _ hp len (Or.inl ⟨q,rfl⟩)

theorem apart {x y u b p : Word} (s : Shape x y u b) (ha : Avoid x y p)
    (hbad : ¬Win x y p) : ∃ q, p=q++u ∧ Win x y q := by
  classical
  unfold Win at hbad
  push Not at hbad
  obtain ⟨r,hpref,hlen,hh⟩ := hbad
  obtain ⟨erp,⟨q,hq⟩⟩ := classify s ha hpref hlen hh
  have e : q++x=p++b := hq.trans erp
  have pu : p=q++u := by
    apply List.append_cancel_right (bs:=b)
    simpa [List.append_assoc,s.splitWord] using e.symm
  refine ⟨q,pu,?_⟩
  intro r' pr pl ht
  have big : q++x <+: p++x := by
    rw [hq]; exact hpref
  have short : r'.length<(p++x).length := by rw [← hq] at hlen; exact pl.trans hlen
  have forced := (classify s ha (pr.trans big) short ht).1
  rw [forced,← e] at pl
  exact (lt_irrefl _ pl)


def Graded (n : ℕ) (f : ℕ → Prop) (P : Word → Prop) :=
  {p : Word // p.length=n ∧ f (p.count true) ∧ P p}

instance (n f P) : Finite (Graded n f P) := by
  let encode : Graded n f P → List.Vector Bool n := fun p => ⟨p.val,p.property.1⟩
  apply Finite.of_injective encode
  intro p q eq
  exact Subtype.ext (congrArg (fun v : List.Vector Bool n => v.val) eq)

instance (n f P) : LinearOrder (Graded n f P) :=
  inferInstanceAs (LinearOrder {p : Word // p.length=n ∧ f (p.count true) ∧ P p})

def changePred {n f P Q} (eq : ∀ p : Word, p.length=n → (P p ↔ Q p)) :
    Graded n f P ≃ Graded n f Q where
  toFun p := ⟨p.val,p.property.1,p.property.2.1,(eq _ p.property.1).mp p.property.2.2⟩
  invFun p := ⟨p.val,p.property.1,p.property.2.1,(eq _ p.property.1).mpr p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def decompose {x y u b : Word} (s : Shape x y u b) (m : ℕ) (f : ℕ → Prop) :
    (Graded (m+u.length) f (Win x y) ⊕
      Graded m (fun k => f (k+u.count true)) (Win x y)) ≃
      Graded (m+u.length) f (Avoid x y) := by
  let left (p : Graded (m+u.length) f (Win x y)) : Graded (m+u.length) f (Avoid x y) :=
    ⟨p.val,p.property.1,p.property.2.1,win_avoids s p.property.2.2⟩
  let right (q : Graded m (fun k => f (k+u.count true)) (Win x y)) :
      Graded (m+u.length) f (Avoid x y) :=
    ⟨q.val++u,by simp [q.property.1],by simpa using q.property.2.1,
       (shifted s q.property.2.2).1⟩
  apply Equiv.ofBijective (Sum.elim left right)
  constructor
  · intro a a' e
    cases a with
    | inl p =>
      cases a' with
      | inl p' => exact congrArg Sum.inl (Subtype.ext (congrArg (fun v : Graded _ _ (Avoid x y) => v.val) e))
      | inr q =>
        have eq : p.val=q.val++u := congrArg Subtype.val e
        exact False.elim ((shifted s q.property.2.2).2 (eq ▸ p.property.2.2))
    | inr q =>
      cases a' with
      | inl p =>
        have eq : q.val++u=p.val := congrArg Subtype.val e
        exact False.elim ((shifted s q.property.2.2).2 (eq.symm ▸ p.property.2.2))
      | inr q' =>
        have eq : q.val++u=q'.val++u := congrArg Subtype.val e
        exact congrArg Sum.inr (Subtype.ext (List.append_cancel_right eq))
  · intro p
    by_cases hw : Win x y p.val
    · exact ⟨Sum.inl ⟨p.val,p.property.1,p.property.2.1,hw⟩,rfl⟩
    · obtain ⟨q,eq,hq⟩ := apart s p.property.2.2 hw
      have hlen := p.property.1
      have hf := p.property.2.1
      rw [eq,List.length_append] at hlen
      rw [eq,List.count_append] at hf
      exact ⟨Sum.inr ⟨q,by omega,hf,hq⟩,Subtype.ext eq.symm⟩

theorem gradeRecurrence {x y u b : Word} (s : Shape x y u b) (m : ℕ) (f : ℕ → Prop) :
    Nat.card (Graded (m+u.length) f (Win x y)) +
    Nat.card (Graded m (fun k => f (k+u.count true)) (Win x y)) =
    Nat.card (Graded (m+u.length) f (Avoid x y)) := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (decompose s m f)

theorem gradeShort {x y u b : Word} (s : Shape x y u b) (n : ℕ) (hn : n<u.length)
    (f : ℕ → Prop) :
    Nat.card (Graded n f (Win x y)) = Nat.card (Graded n f (Avoid x y)) := by
  apply Nat.card_congr
  apply changePred
  intro p hp
  refine ⟨win_avoids s,?_⟩
  intro ha
  by_contra hw
  obtain ⟨q,eq,_⟩ := apart s ha hw
  rw [eq,List.length_append] at hp
  omega

theorem avoidSymm (x y p : Word) : Avoid x y p ↔ Avoid y x p := by
  simp only [Avoid,Hit,or_comm]

theorem winContextCounts {x y u v b c : Word} (sx : Shape x y u b) (sy : Shape y x v c)
    (len : u.length=v.length) (wt : u.count true=v.count true) (n : ℕ) (f : ℕ → Prop) :
    Nat.card (Graded n f (Win x y)) = Nat.card (Graded n f (Win y x)) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have ha : Nat.card (Graded n f (Avoid x y)) = Nat.card (Graded n f (Avoid y x)) :=
      Nat.card_congr (changePred fun p _ => avoidSymm x y p)
    by_cases short : n<u.length
    · rw [gradeShort sx n short f,gradeShort sy n (by omega) f,ha]
    let m := n-u.length
    have eqx : m+u.length=n := by dsimp [m]; omega
    have eqy : m+v.length=n := by omega
    have lt : m<n := by have := sx.upos; omega
    have hx := gradeRecurrence sx m f
    have hy := gradeRecurrence sy m f
    rw [eqx,ha,wt] at hx
    rw [eqy] at hy
    have small := ih m lt (fun k => f (k+v.count true))
    omega


/-- The terminal word ends in x, with neither x nor y ending at an earlier prefix. -/
def First (x y h : Word) : Prop := x <:+ h ∧ ∀ r, r <+: h → r.length<h.length → ¬Hit x y r

noncomputable def appendWinner (x y : Word) (m : ℕ) (f : ℕ → Prop) :
    Graded m (fun k => f (k+x.count true)) (Win x y) ≃
    Graded (m+x.length) f (First x y) := by
  let appendIt (p : Graded m (fun k => f (k+x.count true)) (Win x y)) :
      Graded (m+x.length) f (First x y) :=
    ⟨p.val++x,by simp [p.property.1],by simpa using p.property.2.1,
     ⟨p.val,rfl⟩,p.property.2.2⟩
  apply Equiv.ofBijective appendIt
  constructor
  · intro p q e
    exact Subtype.ext (List.append_cancel_right (bs:=x)
      (congrArg (fun z : Graded _ _ (First x y) => z.val) e))
  · intro z
    obtain ⟨p,hp⟩ := z.property.2.2.1
    have len := z.property.1
    have weight := z.property.2.1
    rw [← hp,List.length_append] at len
    rw [← hp,List.count_append] at weight
    refine ⟨⟨p,by omega,weight,?_⟩,Subtype.ext hp⟩
    simpa only [Win,hp] using z.property.2.2.2

theorem shortFirst {x y : Word} {n : ℕ} (hn : n<x.length) (f : ℕ → Prop) :
    Nat.card (Graded n f (First x y)) = 0 := by
  let : IsEmpty (Graded n f (First x y)) :=
    ⟨fun z => by have hl := z.property.1; have hs := z.property.2.2.1.length_le; omega⟩
  exact Nat.card_of_isEmpty

theorem firstCounts {x y u v b c : Word} (sx : Shape x y u b) (sy : Shape y x v c)
    (len : u.length=v.length) (wt : u.count true=v.count true)
    (wholeWt : x.count true=y.count true) (n : ℕ) (f : ℕ → Prop) :
    Nat.card (Graded n f (First x y)) = Nat.card (Graded n f (First y x)) := by
  have lengths := sx.length_eq
  by_cases short : n<x.length
  · rw [shortFirst short f,shortFirst (show n<y.length by omega) f]
  let m := n-x.length
  have ex : m+x.length=n := by dsimp [m]; omega
  have ey : m+y.length=n := by omega
  have cx := Nat.card_congr (appendWinner x y m f)
  have cy := Nat.card_congr (appendWinner y x m f)
  rw [ex,wholeWt] at cx
  rw [ey] at cy
  exact cx.symm.trans ((winContextCounts sx sy len wt m _).trans cy)

def Border (u x : Word) : Prop := u <+: x ∧ u <:+ x

/-- A visible sufficient condition given in terms of the words' actual prefixes/suffixes. -/
structure SingleBorder (x y b : Word) : Prop where
  prefixB : b <+: x
  suffixB : b <:+ x
  positive : 0<b.length
  proper : b.length<x.length
  unique : ∀ z : Word, 0<z.length → z.length<x.length → Border z x → z=b
  cross : ∀ z : Word, 0<z.length → z.length<x.length → z <+: x → ¬z <:+ y

theorem SingleBorder.shape {x y b u : Word} (h : SingleBorder x y b)
    (len : x.length=y.length) (splitWord : u++b=x) : Shape x y u b := by
  have total := congrArg List.length splitWord
  simp only [List.length_append] at total
  exact ⟨len,splitWord.symm,h.prefixB,h.positive,by have := h.proper; omega,
    fun z hpre pos small hsuf => h.unique z pos small ⟨hpre,hsuf⟩,
    fun z hpre pos small => h.cross z pos small hpre⟩

theorem matchingContexts {x y b c : Word} (hx : SingleBorder x y b) (hy : SingleBorder y x c)
    (wholeLen : x.length=y.length) (wholeWt : x.count true=y.count true)
    (borderLen : b.length=c.length) (borderWt : b.count true=c.count true)
    (n : ℕ) (f : ℕ → Prop) :
    Nat.card (Graded n f (First x y)) = Nat.card (Graded n f (First y x)) := by
  obtain ⟨u,hu⟩ := hx.suffixB
  obtain ⟨v,hv⟩ := hy.suffixB
  have lenu : u.length+b.length=x.length := by rw [← List.length_append,hu]
  have lenv : v.length+c.length=y.length := by rw [← List.length_append,hv]
  have su := hx.shape wholeLen hu
  have sv := hy.shape wholeLen.symm hv
  have wu : u.count true+b.count true=x.count true := by rw [← List.count_append,hu]
  have wv : v.count true+c.count true=y.count true := by rw [← List.count_append,hv]
  exact firstCounts su sv (by omega) (by omega) wholeWt n f

abbrev Histories (x y : Word) (n k : ℕ) := Graded n (fun q => q=k) (First x y)

instance decideHit (x y p : Word) : Decidable (Hit x y p) := by unfold Hit; infer_instance

instance decideFirst (x y h : Word) : Decidable (First x y h) := by
  apply decidable_of_iff (x <:+ h ∧ ∀ r ∈ h.inits, r.length<h.length → ¬Hit x y r)
  simp only [First,List.mem_inits]

def historiesVectorEquiv (x y : Word) (n k : ℕ) :
    {v : List.Vector Bool n // v.val.count true=k ∧ First x y v.val} ≃ Histories x y n k where
  toFun v := ⟨v.val.val,v.val.property,v.property.1,v.property.2⟩
  invFun h := ⟨⟨h.val,h.property.1⟩,h.property.2.1,h.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (x y : Word) (n k : ℕ) : Fintype (Histories x y n k) :=
  Fintype.ofEquiv _ (historiesVectorEquiv x y n k)

def gradedLexBijection {x y b c : Word} (hx : SingleBorder x y b)
    (hy : SingleBorder y x c) (wholeLen : x.length=y.length) (wholeWt : x.count true=y.count true)
    (borderLen : b.length=c.length) (borderWt : b.count true=c.count true)
    (n k : ℕ) : Histories x y n k ≃o Histories y x n k := by
  have hcard : Fintype.card (Histories x y n k) = Fintype.card (Histories y x n k) := by
    simpa only [Nat.card_eq_fintype_card] using
      matchingContexts hx hy wholeLen wholeWt borderLen borderWt n (fun q => q=k)
  exact (Fintype.orderIsoFinOfCardEq _ rfl).symm.trans (Fintype.orderIsoFinOfCardEq _ hcard.symm)

#print axioms matchingContexts
#print axioms gradedLexBijection

def allGrades (x y : Word) :
    {h : Word // First x y h} ≃ Σ n, Σ k, Histories x y n k where
  toFun h := ⟨h.val.length,h.val.count true,⟨h.val,rfl,rfl,h.property⟩⟩
  invFun h := ⟨h.2.2.val,h.2.2.property.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n,k,⟨w,hl,hk,hw⟩⟩
    subst n; subst k; rfl

def allWinningWordsBijection {x y b c : Word} (hx : SingleBorder x y b)
    (hy : SingleBorder y x c) (wholeLen : x.length=y.length) (wholeWt : x.count true=y.count true)
    (borderLen : b.length=c.length) (borderWt : b.count true=c.count true) :
    {h : Word // First x y h} ≃ {h : Word // First y x h} :=
  (allGrades x y).trans ((Equiv.sigmaCongrRight (fun n => Equiv.sigmaCongrRight
    (fun k => (gradedLexBijection hx hy wholeLen wholeWt borderLen borderWt n k).toEquiv))).trans
    (allGrades y x).symm)

theorem preserves {x y b c : Word} (hx : SingleBorder x y b) (hy : SingleBorder y x c)
    (hl : x.length=y.length) (hw : x.count true=y.count true) (bl : b.length=c.length)
    (bw : b.count true=c.count true) (h : {h : Word // First x y h}) :
    let out := allWinningWordsBijection hx hy hl hw bl bw h
    out.val.length=h.val.length ∧ out.val.count true=h.val.count true := by
  let g : Histories x y h.val.length (h.val.count true) := ⟨h.val,rfl,rfl,h.property⟩
  let out := gradedLexBijection hx hy hl hw bl bw _ _ g
  exact ⟨out.property.1,out.property.2.1⟩

/-- Definition 18 of Drexel, Peng and Richey, expressed using the context left after
the final winning word is removed. -/
def PropertyR (x y : Word) : Prop := ∀ p, Win x y p ↔ Win y x p

theorem avoid_of_short {x y p : Word} (lx : p.length<x.length) (ly : p.length<y.length) :
    Avoid x y p := by
  intro r hr e
  have := hr.length_le
  rcases e with hx | hy
  · have := hx.length_le; omega
  · have := hy.length_le; omega

theorem notR_of_distinct_contexts {x y u v b c : Word} (sx : Shape x y u b)
    (sy : Shape y x v c) (len : u.length=v.length) (neq : u≠v) :
    ¬Win x y u ∧ Win y x u ∧ ¬PropertyR x y := by
  have lu : u.length<x.length := by rw [sx.splitWord,List.length_append]; have := sx.bpos; omega
  have ly : u.length<y.length := by rw [← sx.length_eq]; exact lu
  have empty : Win x y [] := by
    intro r _ lr hit
    simp only [List.nil_append] at lr
    rcases hit with a|b
    · have := a.length_le; omega
    · have := b.length_le; have := sx.length_eq; omega
  have left : ¬Win x y u := by simpa using (shifted sx empty).2
  have right : Win y x u := by
    by_contra e
    obtain ⟨q,eq,_⟩ := apart sy (avoid_of_short ly lu) e
    have length := congrArg List.length eq
    simp only [List.length_append] at length
    have qnil : q=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact neq (by simpa [qnil] using eq)
  exact ⟨left,right,fun hr => left ((hr u).mpr right)⟩

theorem notR_from_distinct_markers {x y u v b c : Word} (sx : Shape x y u b)
    (sy : Shape y x v c) (blen : b.length=c.length) (bsmall : b.length≤u.length)
    (diff : b≠c) : ¬PropertyR x y := by
  have lx : u.length+b.length=x.length := by rw [← List.length_append,← sx.splitWord]
  have ly : v.length+c.length=y.length := by rw [← List.length_append,← sy.splitWord]
  have ll := sx.length_eq
  have uv : u.length=v.length := by omega
  apply (notR_of_distinct_contexts sx sy uv ?_).2.2
  intro eq
  have up : u <+: x := ⟨b,sx.splitWord.symm⟩
  have vp : v <+: y := ⟨c,sy.splitWord.symm⟩
  have bu := List.prefix_of_prefix_length_le sx.borderPrefix up bsmall
  have cv := List.prefix_of_prefix_length_le sy.borderPrefix vp (by omega)
  rw [← eq] at cv
  exact diff ((List.prefix_of_prefix_length_le bu cv blen.le).eq_of_length blen)

theorem not_cyclic_swap {x y b : Word} (hx : SingleBorder x y b) :
    ¬∃ a d : Word, x=a++d ∧ y=d++a := by
  have distinct : x≠y := by
    intro eq
    exact hx.cross b hx.positive hx.proper hx.prefixB (eq ▸ hx.suffixB)
  rintro ⟨a,d,rfl,rfl⟩
  by_cases ha : a=[]
  · exact distinct (by simp [ha])
  by_cases hd : d=[]
  · exact distinct (by simp [hd])
  have ap : a <+: a++d := ⟨d,rfl⟩
  have asuf : a <:+ d++a := ⟨d,rfl⟩
  exact hx.cross a (List.length_pos_iff.mpr ha) (by
    simp only [List.length_append]; have := List.length_pos_iff.mpr hd; omega) ap asuf

#print axioms allWinningWordsBijection
#print axioms notR_from_distinct_markers
#print axioms not_cyclic_swap


/-- The marker form makes both exclusions available without selecting the removed contexts
as input. In an n-letter construction using markers of length six, it requires n ≥ 12. -/
theorem outside_swapping_classes {x y b c : Word} (hx : SingleBorder x y b)
    (hy : SingleBorder y x c) (wholeLen : x.length=y.length) (markerLen : b.length=c.length)
    (room : b.length+b.length≤x.length) (different : b≠c) :
    ¬PropertyR x y ∧ ¬∃ a d : Word, x=a++d ∧ y=d++a := by
  obtain ⟨u,hu⟩ := hx.suffixB
  obtain ⟨v,hv⟩ := hy.suffixB
  have lu : u.length+b.length=x.length := by rw [← List.length_append,hu]
  have su := hx.shape wholeLen hu
  have sv := hy.shape wholeLen.symm hv
  exact ⟨notR_from_distinct_markers su sv markerLen (by omega) different,not_cyclic_swap hx⟩

#print axioms preserves
#print axioms outside_swapping_classes
end WordRace
