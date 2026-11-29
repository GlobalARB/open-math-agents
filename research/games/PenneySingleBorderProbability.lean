import research.games.PenneyBias
import research.games.PenneySingleBorder
import Mathlib.Data.Fintype.Fin

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval BigOperators
open Penney.Q24.Race

namespace WordRace
noncomputable section

def ones (x : Word) : Finset (Fin x.length) := Finset.univ.filter (fun i => x.get i=true)

theorem ones_card (x : Word) : (ones x).card=x.count true :=
  Fin.card_filter_univ_eq_vector_get_eq_count true (⟨x,rfl⟩ : List.Vector Bool x.length)

theorem letters_ones (x : Word) (i : Fin x.length) : letters (ones x) i=x.get i := by
  simp [letters,ones]

def observed (ω : Stream) (n : ℕ) : Word := List.ofFn (fun i : Fin n => ω i.val)
def segment (ω : Stream) (a m : ℕ) : Word := List.ofFn (fun i : Fin m => ω (a+i.val))

@[simp] theorem observed_len (ω : Stream) (n : ℕ) : (observed ω n).length=n := List.length_ofFn
theorem observed_add (ω : Stream) (a m : ℕ) :
    observed ω (a+m)=observed ω a ++ segment ω a m := by
  rw [observed,List.ofFn_add]
  rfl

theorem observed_prefix (ω : Stream) {m n : ℕ} (le : m≤n) :
    observed ω m <+: observed ω n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨_,(observed_add _ _ _).symm⟩

theorem prefix_observed_eq {ω : Stream} {h : Word} {n : ℕ} (p : h <+: observed ω n) :
    h=observed ω h.length := by
  have le : h.length≤n := by simpa using p.length_le
  apply (List.prefix_of_prefix_length_le p (observed_prefix ω le) (by simp)).eq_of_length
  simp

theorem atStart_segment (x : Word) (ω : Stream) (a : ℕ) :
    ω∈atStart (ones x) a ↔ segment ω a x.length=x := by
  change (fun i : Fin x.length => ω (a+i.val))=letters (ones x) ↔ _
  constructor
  · intro e
    calc segment ω a x.length = List.ofFn (letters (ones x)) := congrArg List.ofFn e
         _ = x := by rw [funext (letters_ones x),List.ofFn_get]
  · intro e
    funext i
    have h := congrArg (fun l : Word => l[i.val]?) e
    simpa [segment,List.getElem?_ofFn,i.isLt,letters_ones] using h

theorem atStart_suffix (x : Word) (ω : Stream) (a : ℕ) :
    ω∈atStart (ones x) a ↔ x <:+ observed ω (a+x.length) := by
  rw [atStart_segment,observed_add]
  constructor
  · intro e; exact ⟨_,by rw [e]⟩
  · intro h
    have sh : segment ω a x.length <:+ observed ω a ++ segment ω a x.length := ⟨_,rfl⟩
    exact (List.suffix_of_suffix_length_le sh h (by simp [segment])).eq_of_length (by simp [segment])

theorem endHit {x r : Word} {ω : Stream} {n : ℕ} (h : x <:+ r) (pr : r <+: observed ω n) :
    ∃ a, r.length=a+x.length ∧ ω∈atStart (ones x) a := by
  have hl := h.length_le
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm] at ea
  refine ⟨a,ea,(atStart_suffix _ _ _).mpr ?_⟩
  simpa only [← ea,← prefix_observed_eq pr] using h

def cylinder (h : Word) := atStart (ones h) 0

theorem cylinder_iff (ω : Stream) (h : Word) :
    ω∈cylinder h ↔ h=observed ω h.length := by
  rw [cylinder,atStart_segment]
  simp only [segment,observed,Nat.zero_add,eq_comm]

private theorem in_wins {m l : ℕ} {v : Finset (Fin m)} {w : Finset (Fin l)} {ω : Stream} :
    ω ∈ wins v w ↔ ∃ a, ω ∈ atStart v a ∧ ∀ b, b+l ≤ a+m → ω ∉ atStart w b := by
  classical
  simp [wins, apply_ite (ω ∈ ·), ite_prop_iff_or]
  grind

theorem wins_cylinders (x y : Word) (hl : x.length=y.length) (ne : x≠y) :
    wins (ones x) (ones y) = ⋃ h : {h : Word // First x y h}, cylinder h.val := by
  classical
  ext ω
  rw [in_wins,Set.mem_iUnion]
  constructor
  · rintro ⟨a,ha,hy⟩
    have any : ∃ j, ω ∈ atStart (ones x) j := ⟨a,ha⟩
    let j := Nat.find any
    have hj : ω∈atStart (ones x) j := Nat.find_spec any
    have ja : j≤a := Nat.find_min' any ha
    let h := observed ω (j+x.length)
    have win : First x y h := by
      refine ⟨(atStart_suffix _ _ _).mp hj,?_⟩
      intro r pr lr hh
      have lr' : r.length<j+x.length := by simpa [h] using lr
      rcases hh with hx | hy'
      · obtain ⟨a',hr,hit⟩ := endHit hx pr
        exact Nat.find_min any (show a'<j by omega) hit
      · obtain ⟨a',hr,hit⟩ := endHit hy' pr
        exact hy a' (by omega) hit
    exact ⟨⟨h,win⟩,(cylinder_iff ω h).mpr (by simp [h])⟩
  · rintro ⟨⟨h,hfirst⟩,cyl⟩
    have obs := (cylinder_iff ω h).mp cyl
    have pre : h <+: observed ω h.length := obs ▸ List.prefix_rfl
    obtain ⟨a,ha,hx⟩ := endHit hfirst.1 pre
    refine ⟨a,hx,?_⟩
    intro b ble hit
    let r := observed ω (b+y.length)
    have rp : r <+: h := by rw [obs]; exact observed_prefix _ (by omega)
    have hr : y <:+ r := (atStart_suffix _ _ _).mp hit
    by_cases e : b+y.length=h.length
    · have rlen : r.length=h.length := by simpa [r] using e
      have heq := rp.eq_of_length rlen
      rw [heq] at hr
      exact ne ((List.suffix_of_suffix_length_le hfirst.1 hr hl.le).eq_of_length hl)
    · exact hfirst.2 r rp (by simp [r]; omega) (Or.inr hr)



theorem cylinders_disjoint (x y : Word) :
    Pairwise (fun h g : {h : Word // First x y h} => Disjoint (cylinder h.val) (cylinder g.val)) := by
  intro h g ne
  apply Set.disjoint_left.mpr
  intro ω hh hg
  have eh := (cylinder_iff ω h.val).mp hh
  have eg := (cylinder_iff ω g.val).mp hg
  have dir (a b : {h : Word // First x y h}) (ha : a.val=observed ω a.val.length)
      (hb : b.val=observed ω b.val.length) (lt : a.val.length<b.val.length) : False := by
    have pre : a.val <+: b.val := by
      conv_lhs => rw [ha]
      conv_rhs => rw [hb]
      exact observed_prefix ω lt.le
    exact b.property.2 a.val pre lt (Or.inl a.property.1)
  rcases lt_trichotomy h.val.length g.val.length with lt|eq|gt
  · exact dir h g eh eg lt
  · exact ne (Subtype.ext (eh.trans (by rw [eq,← eg])))
  · exact dir g h eg eh gt

theorem cylinder_mass (p : unitInterval) (h : Word) :
    (streamLaw p).real (cylinder h)=(p:ℝ)^(h.count true) * (1-(p:ℝ))^(h.length-h.count true) := by
  rw [cylinder,start_mass,mass,ones_card]

theorem wins_mass_eq {x y b c : Word} (hx : SingleBorder x y b) (hy : SingleBorder y x c)
    (hl : x.length=y.length) (hw : x.count true=y.count true) (bl : b.length=c.length)
    (bw : b.count true=c.count true) (p : unitInterval) :
    win p (ones x) (ones y)=win p (ones y) (ones x) := by
  have ne : x≠y := by
    intro e; exact hx.cross b hx.positive hx.proper hx.prefixB (e ▸ hx.suffixB)
  unfold win
  rw [measureReal_eq_measureReal_iff]
  rw [wins_cylinders x y hl ne,wins_cylinders y x hl.symm ne.symm]
  have mx (h : Word) : MeasurableSet (cylinder h) := measurable_atStart _ _
  rw [measure_iUnion (cylinders_disjoint x y) (fun h => mx h.val),
      measure_iUnion (cylinders_disjoint y x) (fun h => mx h.val)]
  let e := allWinningWordsBijection hx hy hl hw bl bw
  calc
    _ = ∑' h : {h : Word // First x y h}, (streamLaw p) (cylinder (e h).val) := by
      apply tsum_congr
      intro h
      have ep := preserves hx hy hl hw bl bw h
      change (e h).val.length=h.val.length ∧ (e h).val.count true=h.val.count true at ep
      rw [← measureReal_eq_measureReal_iff]
      rw [cylinder_mass,cylinder_mass,ep.1,ep.2]
    _ = _ := e.tsum_eq (fun h : {h : Word // First y x h} => (streamLaw p) (cylinder h.val))

theorem occurs_decides {x y : Word} (hl : x.length=y.length) (ne : x≠y) (ω : Stream)
    (any : ∃ j, ω∈atStart (ones x) j ∨ ω∈atStart (ones y) j) :
    ω∈wins (ones x) (ones y) ∪ wins (ones y) (ones x) := by
  classical
  let j := Nat.find any
  have exclusive : ¬(ω∈atStart (ones x) j ∧ ω∈atStart (ones y) j) := by
    rintro ⟨a,b⟩
    have ex := (atStart_segment x ω j).mp a
    have ey := (atStart_segment y ω j).mp b
    exact ne (ex.symm.trans (hl ▸ ey))
  rcases (Nat.find_spec any) with hx|hy
  · refine Or.inl (in_wins.mpr ⟨j,hx,?_⟩)
    intro a ha hit
    by_cases e : a=j
    · exact exclusive ⟨hx,e ▸ hit⟩
    · exact Nat.find_min any (show a<j by omega) (Or.inr hit)
  · refine Or.inr (in_wins.mpr ⟨j,hy,?_⟩)
    intro a ha hit
    by_cases e : a=j
    · exact exclusive ⟨e ▸ hit,hy⟩
    · exact Nat.find_min any (show a<j by omega) (Or.inl hit)

theorem wins_total {x y : Word} (hl : x.length=y.length) (ne : x≠y) (p : unitInterval)
    (hp : 0<(p:ℝ)) (hp' : (p:ℝ)<1) :
    win p (ones x) (ones y) + win p (ones y) (ones x) = 1 := by
  let X := wins (ones x) (ones y)
  let Y := wins (ones y) (ones x)
  have meas (a b : Word) (l : a.length=b.length) (d : a≠b) : MeasurableSet (wins (ones a) (ones b)) := by
    rw [wins_cylinders a b l d]
    exact MeasurableSet.iUnion (fun _ => measurable_atStart _ _)
  have disj : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    intro ω hx hy
    obtain ⟨a,ha,noY⟩ := in_wins.mp hx
    obtain ⟨b,hb,noX⟩ := in_wins.mp hy
    rcases le_total (a+x.length) (b+y.length) with e|e
    · exact noX _ e ha
    · exact noY _ e hb
  have missBound (J : ℕ) : (streamLaw p).real (X∪Y)ᶜ ≤ (1-mass p (ones x))^J := by
    rw [← miss_mass]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω j hj
    exact hω (occurs_decides hl ne ω ⟨j.val*x.length,Or.inl hj⟩)
  have positive : 0<mass p (ones x) := by unfold mass; positivity
  have leone : mass p (ones x)≤1 := by rw [← start_mass _ _ 0]; exact measureReal_le_one
  have tends := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr leone)
      (show 1-mass p (ones x)<1 by linarith)
  have z : (streamLaw p).real (X∪Y)ᶜ ≤ 0 := ge_of_tendsto' tends missBound
  have cm : (streamLaw p).real (X∪Y)ᶜ = 0 := le_antisymm z measureReal_nonneg
  have mu : MeasurableSet (X∪Y) := (meas x y hl ne).union (meas y x hl.symm ne.symm)
  rw [probReal_compl_eq_one_sub mu,measureReal_union disj (meas y x hl.symm ne.symm)] at cm
  change (streamLaw p).real X + (streamLaw p).real Y=1
  linarith

/-- Under an arbitrary nondegenerate Bernoulli bias, each word wins the strict race
with probability exactly one half. -/
theorem win_half {x y b c : Word} (hx : SingleBorder x y b) (hy : SingleBorder y x c)
    (hl : x.length=y.length) (hw : x.count true=y.count true) (bl : b.length=c.length)
    (bw : b.count true=c.count true) (p : unitInterval) (hp : 0<(p:ℝ)) (hp' : (p:ℝ)<1) :
    win p (ones x) (ones y)=1/2 := by
  have ne : x≠y := by
    intro e; exact hx.cross b hx.positive hx.proper hx.prefixB (e ▸ hx.suffixB)
  have equal := wins_mass_eq hx hy hl hw bl bw p
  have total := wins_total hl ne p hp hp'
  linarith

#print axioms win_half
end
end WordRace
