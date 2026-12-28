import research.games.WindowRace
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi

/-!
# Races of two ordinary words on a uniform iid alphabet

The sample space is an infinite stream of independent uniform letters.
Each window looks at m+1 consecutive letters. Compatible overlaps are
ordinary prefix-suffix matches, including possible self-overlaps.
-/

open MeasureTheory ProbabilityTheory Finset

namespace WindowRace.Words
noncomputable section

abbrev Stream (q : ℕ) := ℕ → Fin q
abbrev Word (q m : ℕ) := Fin (m+1) → Fin q

def iid (q : ℕ) [NeZero q] : Measure (Stream q) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin q)))

instance (q : ℕ) [NeZero q] : IsProbabilityMeasure (iid q) := by
  unfold iid
  infer_instance

variable {q m n : ℕ}

def block (w : Fin n → Fin q) (i : ℕ) : Set (Stream q) :=
  {x | ∀ j : Fin n, x (i+j.val) = w j}

def events (W : Bool → Word q m) : Events (Stream q) := fun b i => block (W b) i

/-- The overlap when v starts d places after u is consistent. -/
def Compatible (u v : Word q m) (d : ℕ) :=
  ∀ i j : Fin (m+1), i.val = d+j.val → u i = v j

instance (u v : Word q m) (d : ℕ) : Decidable (Compatible u v d) := by
  unfold Compatible
  infer_instance

def predecessors (W : Bool → Word q m) (b : Bool) (d : ℕ) :=
  (univ.filter (fun a => Compatible (W a) (W b) d)).card

private def readBlock (q n i : ℕ) (x : Stream q) (j : Fin n) := x (i+j.val)

private theorem measurable_readBlock (q n i : ℕ) : Measurable (readBlock q n i) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (i+j.val))

private theorem block_set (w : Fin n → Fin q) (i : ℕ) :
    block w i = readBlock q n i ⁻¹' {w} := by
  ext x
  exact ⟨fun h => funext h, fun h j => congrFun (show readBlock q n i x = w from h) j⟩

theorem block_measurable (w : Fin n → Fin q) (i : ℕ) : MeasurableSet (block w i) := by
  rw [block_set]
  exact (measurable_readBlock q n i) (measurableSet_singleton _)

variable [NeZero q]

theorem block_prob (w : Fin n → Fin q) (i : ℕ) :
    (iid q).real (block w i) = (1/(q:ℝ))^n := by
  have h : Function.Injective (fun j : Fin n => i+j.val) := by
    intro a b he
    exact Fin.ext (Nat.add_left_cancel he)
  rw [block_set,Measure.real,← Measure.map_apply (measurable_readBlock q n i)
    (measurableSet_singleton _)]
  unfold iid readBlock
  rw [Measure.map_infinitePi_infinitePi_of_inj h,Measure.infinitePi_singleton_of_fintype]
  simp [uniformOn_univ,ENNReal.toReal_pow]

private def determined (S : Finset ℕ) (A : Set (Stream q)) :=
  ∀ x y : Stream q, (∀ i ∈ S, x i = y i) → x ∈ A → y ∈ A

private theorem separated {S T : Finset ℕ} {A B : Set (Stream q)}
    (hST : Disjoint S T) (ha : determined S A) (hb : determined T B) :
    (iid q).real (A ∩ B) = (iid q).real A * (iid q).real B := by
  let f := fun (s : Finset ℕ) (x : Stream q) (j : s) => x j.val
  have eq {s : Finset ℕ} {U : Set (Stream q)} (hu : determined s U) :
      f s ⁻¹' (f s '' U) = U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact hu y x (fun j hj => congrFun he ⟨j,hj⟩) hy
    · exact fun h => ⟨x,h,rfl⟩
  have h : iIndepFun (fun i (x : Stream q) => x i) (iid q) :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => uniformOn (Set.univ : Set (Fin q)))
      (X:=fun _ z => z) (fun _ => measurable_id)
  have hfg : IndepFun (f S) (f T) (iid q) :=
    h.indepFun_finset S T hST (fun j => measurable_pi_apply j)
  have hp := hfg.measure_inter_preimage_eq_mul (f S '' A) (f T '' B)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  rw [eq ha,eq hb] at hp
  simp only [Measure.real,hp,ENNReal.toReal_mul]

private theorem independent_past (W : Bool → Word q m) (i n : ℕ) {A : Set (Stream q)}
    (ha : determined (Ico i (i+n)) A) :
    (iid q).real (avoid (events W) (i-m) ∩ A) =
      survive (iid q) (events W) (i-m) * (iid q).real A := by
  unfold survive
  refine separated (S:=range i) ?_ ?_ ha
  · rw [disjoint_left]
    simp only [mem_range,mem_Ico]
    omega
  · intro x y he hx t ht hy
    have back (b : Bool) (h : y ∈ events W b t) : x ∈ events W b t := by
      intro j
      rw [he _ (mem_range.mpr (by omega : t+j.val < i))]
      exact h j
    exact hx t ht (Or.imp (back false) (back true) hy)

omit [NeZero q] in
private theorem exclusive {W : Bool → Word q m} (hw : W false ≠ W true) (i : ℕ) :
    Disjoint (events W false i) (events W true i) := by
  rw [Set.disjoint_left]
  exact fun _ h₁ h₂ => hw (funext fun j => (h₁ j).symm.trans (h₂ j))

private def merged (u v : Word q m) {d : ℕ} (hd : d ≤ m+1) :
    Fin (m+1+d) → Fin q :=
  fun j => if h : j.val < d then u ⟨j.val,h.trans_le hd⟩
    else v ⟨j.val-d,by omega⟩

omit [NeZero q] in
private theorem block_inter (u v : Word q m) {d : ℕ} (hd : d ≤ m+1)
    (h : Compatible u v d) (i : ℕ) :
    block u i ∩ block v (i+d) = block (merged u v hd) i := by
  ext x
  constructor
  · rintro ⟨hu,hv⟩ j
    unfold merged
    split
    · rename_i hj
      exact hu ⟨j.val,hj.trans_le hd⟩
    · rename_i hj
      have hz := hv ⟨j.val-d,by omega⟩
      change x (i+d+(j.val-d)) = _ at hz
      rw [show i+d+(j.val-d)=i+j.val by omega] at hz
      exact hz
  · intro hx
    constructor
    · intro j
      have hz := hx ⟨j.val,by omega⟩
      change x (i+j.val) = merged u v hd ⟨j.val,_⟩ at hz
      rw [hz]
      unfold merged
      split
      · rfl
      · rename_i hj
        change ¬ j.val < d at hj
        exact (h j ⟨j.val-d,by omega⟩ (by dsimp; omega)).symm
    · intro j
      have hz := hx ⟨d+j.val,by omega⟩
      change x (i+(d+j.val)) = merged u v hd ⟨d+j.val,_⟩ at hz
      rw [add_assoc,hz]
      unfold merged
      rw [dif_neg (by dsimp; omega)]
      exact congrArg v (Fin.ext (by dsimp; omega))

/-- Incompatible pairs are impossible. A compatible pair specifies exactly m+1+d letters. -/
theorem pair_prob (u v : Word q m) (i : ℕ) {d : ℕ} (hd : d ≤ m+1) :
    (iid q).real (block u i ∩ block v (i+d)) =
      if Compatible u v d then (1/(q:ℝ))^(m+1) * (1/(q:ℝ))^d else 0 := by
  split
  · rename_i h
    rw [block_inter u v hd h,block_prob,pow_add]
  · rename_i h
    have empty : block u i ∩ block v (i+d) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hu,hv⟩
      apply h
      intro j l hj
      rw [← hu j,← hv l,hj,add_assoc]
    simp [empty]

private theorem hit_prob {W : Bool → Word q m} (hw : W false ≠ W true)
    (b : Bool) (i : ℕ) {d : ℕ} (hd : d ≤ m+1) :
    (iid q).real (hit (events W) i ∩ events W b (i+d)) =
      (predecessors W b d:ℝ) * (1/(q:ℝ))^(m+1) * (1/(q:ℝ))^d := by
  have hdj : Disjoint (events W false i ∩ events W b (i+d))
      (events W true i ∩ events W b (i+d)) :=
    (exclusive hw i).mono Set.inter_subset_left Set.inter_subset_left
  rw [hit,Set.union_inter_distrib_right,measureReal_union hdj
    ((block_measurable (W true) i).inter (block_measurable (W b) (i+d)))]
  unfold events
  rw [pair_prob _ _ _ hd,pair_prob _ _ _ hd,predecessors,natCast_card_filter]
  simp only [Fintype.sum_bool]
  split_ifs <;> ring

theorem overlap_eq {W : Bool → Word q m} (hw : W false ≠ W true)
    (b : Bool) {d : ℕ} (hd : d ≤ m+1) :
    overlap (iid q) (events W) b d =
      (predecessors W b d:ℝ) * (1/(q:ℝ))^(m+1) * (1/(q:ℝ))^d := by
  simpa only [overlap,zero_add] using hit_prob hw b 0 hd

theorem overlap_le {W : Bool → Word q m} (hw : W false ≠ W true)
    (b : Bool) {d : ℕ} (hd : d ≤ m+1) :
    overlap (iid q) (events W) b d ≤ 2 * (1/(q:ℝ))^(m+1) * (1/(q:ℝ))^d := by
  rw [overlap_eq hw b hd]
  have h : predecessors W b d ≤ 2 := by
    unfold predecessors
    apply le_trans (card_filter_le _ _)
    simp
  have h' : (predecessors W b d:ℝ) ≤ 2 := by exact_mod_cast h
  gcongr

theorem law {W : Bool → Word q m} (hw : W false ≠ W true) :
    Law (iid q) (events W) m ((1/(q:ℝ))^(m+1)) := by
  refine ⟨fun b i => block_measurable (W b) i, exclusive hw, ?_, ?_⟩
  · intro b i
    rw [← block_prob (W b) i]
    apply independent_past W i (m+1)
    intro x y he hx j
    rw [← he (i+j.val) (mem_Ico.mpr ⟨by omega,by omega⟩)]
    exact hx j
  · intro b i d _ hd
    rw [overlap_eq hw b hd,← hit_prob hw b i hd]
    apply independent_past W i (m+1+d)
    intro x y he hx
    have front (a : Bool) (ha : x ∈ events W a i) : y ∈ events W a i := by
      intro j
      rw [← he (i+j.val) (mem_Ico.mpr ⟨by omega,by omega⟩)]
      exact ha j
    refine ⟨Or.imp (front false) (front true) hx.1,?_⟩
    intro j
    rw [← he (i+d+j.val) (mem_Ico.mpr ⟨by omega,by omega⟩)]
    exact hx.2 j


/-- A smaller number of admissible immediate predecessor words gives a strict
advantage at every positive first-hit start. At start zero the probabilities
coincide. This compares exact stopping lengths for arbitrary distinct words. -/
theorem uniform_words {W : Bool → Word q m} (hw : W false ≠ W true)
    (hq : 4 ≤ q) (hm : 0 < m) (b : Bool)
    (hcount : predecessors W b 1 < predecessors W (!b) 1)
    {t : ℕ} (ht : 0 < t) :
    first (iid q) (events W) (!b) t < first (iid q) (events W) b t := by
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hx : 0 < 1/(q:ℝ) := by positivity
  have hx' : 1/(q:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hq'
  apply (law hw).geometric_wins hm hx hx' (fun a _ hd => overlap_le hw a hd) b _ ht
  rw [overlap_eq hw (!b) (by omega : 1 ≤ m+1),overlap_eq hw b (by omega : 1 ≤ m+1),pow_one]
  have hc : (predecessors W b 1 : ℝ)+1 ≤ predecessors W (!b) 1 := by
    exact_mod_cast (show predecessors W b 1 + 1 ≤ predecessors W (!b) 1 from hcount)
  have hm' : 0 ≤ (1/(q:ℝ))^(m+1) * (1/(q:ℝ)) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hc hm']

#print axioms uniform_words

end
end WindowRace.Words
