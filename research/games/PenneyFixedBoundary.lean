import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Conditional border counts of uniform binary words with fixed end blocks. -/
namespace GlobalARB.PenneyBoundaries

abbrev W (n : ℕ) := Fin n → Bool
abbrev Face (B h : ℕ) := W h × W B
abbrev Completion (B h t : ℕ) := Face B h × (W t × Face B h)

def front {B h : ℕ} (P : W B) (F : Face B h) : List Bool :=
  List.ofFn P ++ (List.ofFn F.1 ++ List.ofFn F.2)

def back {B h : ℕ} (S : W B) (G : Face B h) : List Bool :=
  List.ofFn G.2 ++ (List.ofFn G.1 ++ List.ofFn S)

def assemble {B h t : ℕ} (P S : W B) (z : Completion B h t) : List Bool :=
  front P z.1 ++ (List.ofFn z.2.1 ++ back S z.2.2)

def overlap (k : ℕ) (x y : List Bool) : Prop := x.drop (x.length-k) = y.take k

instance {k x y} : Decidable (overlap k x y) := inferInstanceAs (Decidable (x.drop (x.length-k) = y.take k))

@[simp] theorem length_front {B h} (P : W B) (F : Face B h) :
    (front P F).length = B+(h+B) := by simp [front]

@[simp] theorem length_back {B h} (S : W B) (G : Face B h) :
    (back S G).length = B+(h+B) := by simp [back]

@[simp] theorem length_assemble {B h t} (P S : W B) (z : Completion B h t) :
    (assemble P S z).length = (B+(h+B)) + (t+(B+(h+B))) := by simp [assemble]

/-- Literal suffix-prefix equality depends on only the source back and target front faces. -/
theorem overlap_iff {B h t} (Px Sx Py Sy : W B) (x y : Completion B h t) :
    overlap (B+(h+B)) (assemble Px Sx x) (assemble Py Sy y) ↔
      back Sx x.2.2 = front Py y.1 := by
  unfold overlap
  rw [length_assemble]
  have ex : (B+(h+B)) + (t+(B+(h+B))) - (B+(h+B)) =
      (front Px x.1 ++ List.ofFn x.2.1).length := by simp; omega
  rw [ex]
  unfold assemble
  rw [← List.append_assoc (front Px x.1), List.drop_left]
  conv_lhs => rhs; rw [← length_front Py y.1, List.take_left]

theorem faces_iff {B h} (P S : W B) (G F : Face B h) :
    back S G = front P F ↔ G.2 = P ∧ G.1 = F.1 ∧ S = F.2 := by
  constructor
  · intro e
    obtain ⟨e1,e23⟩ := List.append_inj e (by simp)
    obtain ⟨e2,e3⟩ := List.append_inj e23 (by simp)
    exact ⟨List.ofFn_inj.mp e1,List.ofFn_inj.mp e2,List.ofFn_inj.mp e3⟩
  · rintro ⟨e1,e2,e3⟩
    simp [front,back,e1,e2,e3]

/-- Conditional on any remaining coordinates, matches are freely indexed by one h-bit word. -/
def matchedFaces {B h} (P S : W B) :
    {z : Face B h × Face B h // back S z.1 = front P z.2} ≃ W h where
  toFun z := z.1.1.1
  invFun u := ⟨((u,P),(u,S)), rfl⟩
  left_inv := by
    rintro ⟨⟨⟨u,c⟩,⟨v,a⟩⟩,e⟩
    have ec : c = P ∧ u = v ∧ S = a := (faces_iff _ _ _ _).mp e
    obtain ⟨rfl,rfl,rfl⟩ := ec
    rfl
  right_inv _ := rfl

/-- Complete word coordinates, including both freely chosen end blocks. -/
def wholeEquiv (B h t : ℕ) :
    (W B × (W B × Completion B h t)) ≃ W ((B+(h+B))+(t+(B+(h+B)))) :=
  let f : W B × (W h × W B) ≃ W (B+(h+B)) :=
    (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv h B)).trans (Fin.appendEquiv B (h+B))
  let pack : (W B × (W B × Completion B h t)) ≃
      (W B × (W h × W B)) × (W t × (W B × (W h × W B))) :=
    { toFun := fun ⟨p,s,⟨u,a⟩,m,⟨v,c⟩⟩ => ((p,u,a),m,c,v,s)
      invFun := fun ⟨⟨p,u,a⟩,m,c,v,s⟩ => (p,s,(u,a),m,(v,c))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  pack.trans ((Equiv.prodCongr f ((Equiv.prodCongr (Equiv.refl _) f).trans
    (Fin.appendEquiv t (B+(h+B))))).trans (Fin.appendEquiv _ _))

@[simp] theorem ofFn_wholeEquiv {B h t} (P S : W B) (z : Completion B h t) :
    List.ofFn (wholeEquiv B h t (P,S,z)) = assemble P S z := by
  change List.ofFn (Fin.append (Fin.append P (Fin.append z.1.1 z.1.2))
    (Fin.append z.2.1 (Fin.append z.2.2.2 (Fin.append z.2.2.1 S)))) = _
  simp [List.ofFn_fin_append,assemble,front,back]

/-- Outside may encode any condition on the untouched coordinates, including prescribed
central bits in either word and unused faces in a two-word comparison. -/
theorem outside_count {B h : ℕ} (P S : W B) (Outside : Type*) [Fintype Outside] :
    Fintype.card (Outside × {z : Face B h × Face B h // back S z.1 = front P z.2})
        * 2^(B+(h+B)) = Fintype.card (Outside × (Face B h × Face B h)) := by
  simp only [Fintype.card_prod, Fintype.card_congr (matchedFaces P S : _ ≃ W h)]
  simp [W,pow_add]
  ring

/-- Exactly the fraction 2^(-k) of fixed-boundary completions have the given self overlap. -/
theorem self_count {B h t : ℕ} (P S : W B) :
    Fintype.card {z : Completion B h t //
      overlap (B+(h+B)) (assemble P S z) (assemble P S z)} * 2^(B+(h+B)) =
        Fintype.card (Completion B h t) := by
  let e : {z : Completion B h t // overlap (B+(h+B)) (assemble P S z) (assemble P S z)} ≃
      W t × {w : Face B h × Face B h // back S w.1 = front P w.2} :=
    { toFun := fun z => (z.1.2.1, ⟨(z.1.2.2,z.1.1),(overlap_iff _ _ _ _ _ _).mp z.2⟩)
      invFun := fun ⟨m,⟨⟨g,f⟩,e⟩⟩ => ⟨(f,m,g),(overlap_iff _ _ _ _ _ _).mpr e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, outside_count]
  simp [Completion,Fintype.card_prod]
  ring

abbrev CrossOutside (B h t : ℕ) := Face B h × (W t × (W t × Face B h))

/-- Exactly the fraction 2^(-k) of ordered pairs of fixed-boundary completions have
a specified directed cross overlap. Either direction follows by swapping the inputs. -/
theorem cross_count {B h t : ℕ} (Px Sx Py Sy : W B) :
    Fintype.card {z : Completion B h t × Completion B h t //
      overlap (B+(h+B)) (assemble Px Sx z.1) (assemble Py Sy z.2)} * 2^(B+(h+B)) =
        Fintype.card (Completion B h t × Completion B h t) := by
  let e : {z : Completion B h t × Completion B h t //
      overlap (B+(h+B)) (assemble Px Sx z.1) (assemble Py Sy z.2)} ≃
      CrossOutside B h t × {w : Face B h × Face B h // back Sx w.1 = front Py w.2} :=
    { toFun := fun z => ((z.1.1.1,z.1.1.2.1,z.1.2.2.1,z.1.2.2.2),
        ⟨(z.1.1.2.2,z.1.2.1),(overlap_iff _ _ _ _ _ _).mp z.2⟩)
      invFun := fun ⟨⟨f,m,n,g⟩,⟨⟨g',f'⟩,e⟩⟩ =>
        ⟨((f,m,g'),(f',n,g)),(overlap_iff _ _ _ _ _ _).mpr e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, outside_count]
  simp [Completion,CrossOutside,Fintype.card_prod]
  ring

#print axioms wholeEquiv
#print axioms ofFn_wholeEquiv
#print axioms overlap_iff
#print axioms outside_count
#print axioms self_count
#print axioms cross_count
abbrev Fixed {B : ℕ} (n : ℕ) (P S : W B) :=
  {w : W n // (List.ofFn w).take B = List.ofFn P ∧ (List.ofFn w).drop (n-B) = List.ofFn S}

theorem end_letters {B h t} (P S : W B) (z : Completion B h t) :
    (assemble P S z).take B = List.ofFn P ∧
      (assemble P S z).drop ((B+(h+B))+(t+(B+(h+B)))-B) = List.ofFn S := by
  constructor
  · unfold assemble front
    rw [List.append_assoc]
    simpa only [List.length_ofFn] using (List.take_left (l₁:=List.ofFn P)
      (l₂:=(List.ofFn z.1.1 ++ List.ofFn z.1.2) ++ (List.ofFn z.2.1 ++ back S z.2.2)))
  · let before := front P z.1 ++ (List.ofFn z.2.1 ++ (List.ofFn z.2.2.2 ++ List.ofFn z.2.2.1))
    have hl : (B+(h+B))+(t+(B+(h+B)))-B=before.length := by simp [before]; omega
    have he : assemble P S z = before ++ List.ofFn S := by
      simp [before,assemble,back,List.append_assoc]
    rw [hl,he,List.drop_left]

/-- Uniform fixed-prefix/suffix words are exactly uniform independent coordinates of a completion. -/
def completionEquiv {B h t} (P S : W B) :
    Completion B h t ≃ Fixed ((B+(h+B))+(t+(B+(h+B)))) P S where
  toFun z := ⟨wholeEquiv B h t (P,S,z), by simpa using end_letters P S z⟩
  invFun w := ((wholeEquiv B h t).symm w.1).2.2
  left_inv := by intro z; simp
  right_inv := by
    rintro ⟨w,hw⟩
    obtain ⟨⟨p,s,z⟩,rfl⟩ := (wholeEquiv B h t).surjective w
    simp only [ofFn_wholeEquiv] at hw
    have e := end_letters p s z
    have hp := List.ofFn_inj.mp (e.1.symm.trans hw.1)
    have hs := List.ofFn_inj.mp (e.2.symm.trans hw.2)
    subst p
    subst s
    apply Subtype.ext
    simp

@[simp] theorem ofFn_completion {B h t} (P S : W B) (z : Completion B h t) :
    List.ofFn ((completionEquiv P S z).1) = assemble P S z := ofFn_wholeEquiv P S z

theorem fixed_self_count {B n k : ℕ} (hk : 2*B ≤ k) (hn : 2*k ≤ n) (P S : W B) :
    Fintype.card {z : Fixed n P S // overlap k (List.ofFn z.1) (List.ofFn z.1)} * 2^k =
      Fintype.card (Fixed n P S) := by
  obtain ⟨h,rfl⟩ : ∃h,k=B+(h+B) := ⟨k-2*B,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,n=(B+(h+B))+(t+(B+(h+B))) := ⟨n-2*(B+(h+B)),by omega⟩
  let e := completionEquiv (h:=h) (t:=t) P S
  let f := e.subtypeEquiv (p:=fun z => overlap (B+(h+B)) (assemble P S z) (assemble P S z))
    (q:=fun z => overlap (B+(h+B)) (List.ofFn z.1) (List.ofFn z.1)) (fun z => by simp [e])
  rw [← Fintype.card_congr f,← Fintype.card_congr e]
  exact self_count P S

theorem fixed_cross_count {B n k : ℕ} (hk : 2*B ≤ k) (hn : 2*k ≤ n) (Px Sx Py Sy : W B) :
    Fintype.card {z : Fixed n Px Sx × Fixed n Py Sy //
      overlap k (List.ofFn z.1.1) (List.ofFn z.2.1)} * 2^k =
      Fintype.card (Fixed n Px Sx × Fixed n Py Sy) := by
  obtain ⟨h,rfl⟩ : ∃h,k=B+(h+B) := ⟨k-2*B,by omega⟩
  obtain ⟨t,rfl⟩ : ∃t,n=(B+(h+B))+(t+(B+(h+B))) := ⟨n-2*(B+(h+B)),by omega⟩
  let e := Equiv.prodCongr (completionEquiv (h:=h) (t:=t) Px Sx) (completionEquiv (h:=h) (t:=t) Py Sy)
  let f := e.subtypeEquiv (p:=fun z => overlap (B+(h+B)) (assemble Px Sx z.1) (assemble Py Sy z.2))
    (q:=fun z => overlap (B+(h+B)) (List.ofFn z.1.1) (List.ofFn z.2.1)) (fun z => by simp [e])
  rw [← Fintype.card_congr f,← Fintype.card_congr e]
  exact cross_count Px Sx Py Sy

#print axioms fixed_self_count
#print axioms fixed_cross_count

end GlobalARB.PenneyBoundaries
