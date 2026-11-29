import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic

namespace Erdos101.FiveAnchor.AffineCertificate
open EuclideanGeometry
open scoped EuclideanGeometry

/-- Collinearity in the project's Euclidean plane in integer-compatible coordinates.
The parametrization follows the line charts used in Erdős 101 reduction R1. -/
theorem line_iff_det {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ,a,b] ↔ (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0) = 0 := by
  have param : p ∈ line[ℝ,a,b] ↔ ∃ t : ℝ, ∀ i, p i = a i+t*(b i-a i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t,ht⟩
      refine ⟨t,?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  rw [param]
  constructor
  · rintro ⟨t,ht⟩
    rw [ht 0,ht 1]
    ring
  · intro h
    by_cases h0 : b 0 = a 0
    · have h1 : b 1 ≠ a 1 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      have hdiff : b 1-a 1 ≠ 0 := sub_ne_zero.mpr h1
      refine ⟨(p 1-a 1)/(b 1-a 1), ?_⟩
      intro i
      fin_cases i <;> dsimp
      · rw [h0] at h ⊢
        simp only [sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hdiff, false_or, sub_eq_zero] at h
        simpa using h
      · field_simp
        ring
    · have hdiff : b 0-a 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(p 0-a 0)/(b 0-a 0), ?_⟩
      intro i
      fin_cases i <;> dsimp
      · field_simp
        ring
      · field_simp
        linarith

section Transfer
variable {n : ℕ} (P : Fin n → ℝ²) (hP : Function.Injective P)
variable (support : Fin n → Fin n → Finset (Fin n))
variable (hinc : ∀ i j, i ≠ j → ∀ k, k ∈ support i j ↔ P k ∈ line[ℝ,P i,P j])

include hP hinc

theorem pair_ncard {i j : Fin n} (hn : i ≠ j) :
    ((↑(line[ℝ,P i,P j]) : Set ℝ²) ∩ Set.range P).ncard = (support i j).card := by
  have hs : P '' (↑(support i j) : Set (Fin n)) = (↑(line[ℝ,P i,P j]) : Set ℝ²) ∩ Set.range P := by
    ext x
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(hinc i j hn k).mp hk, ⟨k,rfl⟩⟩
    · rintro ⟨hk,⟨k,rfl⟩⟩
      exact ⟨k,(hinc i j hn k).mpr hk,rfl⟩
  rw [← hs,Set.ncard_image_of_injective _ hP,Set.ncard_coe_finset]

theorem cap_of_supports (hcap : ∀ i j, i ≠ j → (support i j).card ≤ 4) :
    NonCollinearFor 5 (Set.range P) := by
  intro W hW hfin hsize hcol
  obtain ⟨a,ha,b,hb,hab⟩ := (Set.one_lt_ncard hfin).mp (by omega : 1 < W.ncard)
  obtain ⟨i,rfl⟩ := hW ha
  obtain ⟨j,rfl⟩ := hW hb
  have hn : i ≠ j := fun e => hab (congrArg P e)
  have hsub : W ⊆ (↑(line[ℝ,P i,P j]) : Set ℝ²) ∩ Set.range P :=
    fun p hp => ⟨hcol.mem_affineSpan_of_mem_of_ne ha hb hp hab,hW hp⟩
  have hle := Set.ncard_le_ncard hsub ((Set.finite_range P).subset Set.inter_subset_right)
  rw [pair_ncard P hP support hinc hn] at hle
  exact (by have hh := hcap i j hn; omega : False)

theorem rich_count {r : ℕ} (key : Fin r → Fin n × Fin n)
    (hd : ∀ a, (key a).1 ≠ (key a).2)
    (hfour : ∀ a, (support (key a).1 (key a).2).card = 4)
    (hu : ∀ a b, support (key a).1 (key a).2 = support (key b).1 (key b).2 → a=b)
    (hall : ∀ i j, i ≠ j → (support i j).card = 4 → ∃ a, support i j = support (key a).1 (key a).2) :
    (linesWithPointsFor 4 (Set.range P)).ncard = r := by
  let rep (a : Fin r) := line[ℝ,P (key a).1,P (key a).2]
  have eqset : linesWithPointsFor 4 (Set.range P) = Set.range rep := by
    ext L
    constructor
    · rintro ⟨⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hne,rfl⟩,hc⟩
      have hn : i ≠ j := fun e => hne (congrArg P e)
      obtain ⟨a,hs⟩ := hall i j hn ((pair_ncard P hP support hinc hn).symm.trans hc)
      have inc {k : Fin n} (h : P k ∈ line[ℝ,P i,P j]) : P k ∈ rep a :=
        (hinc _ _ (hd a) k).mp (hs ▸ (hinc i j hn k).mpr h)
      refine ⟨a,?_⟩
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (inc (left_mem_affineSpan_pair ..)) (inc (right_mem_affineSpan_pair ..)) hne).symm
    · rintro ⟨a,rfl⟩
      refine ⟨⟨_,⟨(key a).1,rfl⟩,_,⟨(key a).2,rfl⟩,hP.ne (hd a),rfl⟩,?_⟩
      exact (pair_ncard P hP support hinc (hd a)).trans (hfour a)
  have inj : Function.Injective rep := by
    intro a b he
    apply hu a b
    ext k
    exact (hinc _ _ (hd a) k).trans ((he ▸ Iff.rfl : P k ∈ rep a ↔ P k ∈ rep b).trans (hinc _ _ (hd b) k).symm)
  rw [eqset,Set.ncard_range_of_injective inj]
  simp
end Transfer
def coords (i : Fin 15) : ℤ × ℤ :=
  match i.val with
  | 0 => (1680, 0)
  | 1 => (0, 840)
  | 2 => (0, 0)
  | 3 => (240, 240)
  | 4 => (210, 105)
  | 5 => (560, 560)
  | 6 => (0, -840)
  | 7 => (112, 112)
  | 8 => (336, 672)
  | 9 => (0, 120)
  | 10 => (336, 0)
  | 11 => (280, 140)
  | 12 => (420, 210)
  | 13 => (168, 252)
  | 14 => (240, 0)
  | _ => (0,0)

noncomputable def X (i : Fin 15) : ℝ² :=
  WithLp.toLp 2 ![((coords i).1 : ℝ), ((coords i).2 : ℝ)]

@[simp] theorem X0 (i : Fin 15) : X i 0 = ((coords i).1 : ℝ) := rfl
@[simp] theorem X1 (i : Fin 15) : X i 1 = ((coords i).2 : ℝ) := rfl

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
private theorem coords_inj : Function.Injective coords := by
  intro i
  fin_cases i <;> decide

theorem X_inj : Function.Injective X := by
  intro i j he
  apply coords_inj
  have h0 := congrArg (fun p : ℝ² => p 0) he
  have h1 := congrArg (fun p : ℝ² => p 1) he
  apply Prod.ext
  · change ((coords i).1 : ℝ) = ((coords j).1 : ℝ) at h0
    exact_mod_cast h0
  · change ((coords i).2 : ℝ) = ((coords j).2 : ℝ) at h1
    exact_mod_cast h1

def support (i j : Fin 15) : Finset (Fin 15) :=
  let a := coords i
  let b := coords j
  Finset.univ.filter fun k =>
    let c := coords k
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) = 0

theorem support_inc (i j : Fin 15) (hn : i ≠ j) (k : Fin 15) :
    k ∈ support i j ↔ X k ∈ line[ℝ,X i,X j] := by
  rw [line_iff_det (X_inj.ne hn)]
  simp only [support,Finset.mem_filter, Finset.mem_univ, true_and,X0,X1]
  norm_cast

def key (i : Fin 11) : Fin 15 × Fin 15 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)
  | 10 => (5, 6)
  | _ => (0,1)

def which (i j : Fin 15) : Fin 11 :=
  match i.val,j.val with
  | 0,1 | 0,5 | 0,8 | 1,0 | 1,5 | 1,8 | 5,0 | 5,1 | 5,8 | 8,0 | 8,1 | 8,5 => 0
  | 0,2 | 0,10 | 0,14 | 2,0 | 2,10 | 2,14 | 10,0 | 10,2 | 10,14 | 14,0 | 14,2 | 14,10 => 1
  | 0,3 | 0,12 | 0,13 | 3,0 | 3,12 | 3,13 | 12,0 | 12,3 | 12,13 | 13,0 | 13,3 | 13,12 => 2
  | 0,4 | 0,7 | 0,9 | 4,0 | 4,7 | 4,9 | 7,0 | 7,4 | 7,9 | 9,0 | 9,4 | 9,7 => 3
  | 1,2 | 1,6 | 1,9 | 2,1 | 2,6 | 2,9 | 6,1 | 6,2 | 6,9 | 9,1 | 9,2 | 9,6 => 4
  | 1,3 | 1,10 | 1,11 | 3,1 | 3,10 | 3,11 | 10,1 | 10,3 | 10,11 | 11,1 | 11,3 | 11,10 => 5
  | 1,4 | 1,13 | 1,14 | 4,1 | 4,13 | 4,14 | 13,1 | 13,4 | 13,14 | 14,1 | 14,4 | 14,13 => 6
  | 2,3 | 2,5 | 2,7 | 3,2 | 3,5 | 3,7 | 5,2 | 5,3 | 5,7 | 7,2 | 7,3 | 7,5 => 7
  | 2,4 | 2,11 | 2,12 | 4,2 | 4,11 | 4,12 | 11,2 | 11,4 | 11,12 | 12,2 | 12,4 | 12,11 => 8
  | 3,4 | 3,6 | 3,8 | 4,3 | 4,6 | 4,8 | 6,3 | 6,4 | 6,8 | 8,3 | 8,4 | 8,6 => 9
  | 5,6 | 5,10 | 5,12 | 6,5 | 6,10 | 6,12 | 10,5 | 10,6 | 10,12 | 12,5 | 12,6 | 12,10 => 10
  | _,_ => 0

private theorem key_ne : ∀ a, (key a).1 ≠ (key a).2 := by decide
private theorem key_four : ∀ a, (support (key a).1 (key a).2).card = 4 := by
  intro a; fin_cases a <;> decide
private theorem key_inj : ∀ a b, support (key a).1 (key a).2 = support (key b).1 (key b).2 → a=b := by
  intro a; fin_cases a <;> decide
private theorem key_all : ∀ i j : Fin 15, i ≠ j →
    (support i j).card ≤ 4 ∧ ((support i j).card = 4 →
    support i j = support (key (which i j)).1 (key (which i j)).2) := by
  intro i; fin_cases i <;> decide

noncomputable def T : Finset ℝ² := Finset.univ.image X
noncomputable def B : Finset ℝ² := (Finset.univ.filter (fun i : Fin 15 => i.val<5)).image X

theorem T_eq : (T : Set ℝ²) = Set.range X := by ext x; simp [T]
theorem mem_B (i : Fin 15) : X i ∈ B ↔ i.val < 5 := by
  simp [B, X_inj.eq_iff]

def witnesses (k : Fin 15) : Fin 15 × Fin 15 × Fin 15 × Fin 15 :=
  match k.val with
  | 5 => (0, 1, 2, 3)
  | 6 => (1, 2, 3, 4)
  | 7 => (0, 4, 2, 3)
  | 8 => (0, 1, 3, 4)
  | 9 => (0, 4, 1, 2)
  | 10 => (0, 2, 1, 3)
  | 11 => (1, 3, 2, 4)
  | 12 => (0, 3, 2, 4)
  | 13 => (0, 3, 1, 4)
  | 14 => (0, 2, 1, 4)
  | _ => (0,1,2,3)

private theorem witness_cert (k : Fin 15) (hk : 5 ≤ k.val) :
    let w := witnesses k
    w.1.val < 5 ∧ w.2.1.val < 5 ∧ w.2.2.1.val < 5 ∧ w.2.2.2.val < 5 ∧
      w.1 ≠ w.2.1 ∧ w.2.2.1 ≠ w.2.2.2 ∧ k ∈ support w.1 w.2.1 ∧
      k ∈ support w.2.2.1 w.2.2.2 ∧ w.1 ∉ support w.2.2.1 w.2.2.2 := by
  revert hk; fin_cases k <;> decide

theorem affine_sharpness : ∃ (T B : Finset ℝ²), B ⊆ T ∧ B.card = 5 ∧ T.card = 15 ∧
    NonCollinearFor 5 (T : Set ℝ²) ∧
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard = 11 := by
  refine ⟨T,B,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.image_subset_image (Finset.filter_subset _ _)
  · rw [B,Finset.card_image_of_injective _ X_inj]
    decide
  · rw [T,Finset.card_image_of_injective _ X_inj]
    decide
  · rw [T_eq]
    exact cap_of_supports X X_inj support support_inc (fun i j hij => (key_all i j hij).1)
  · intro p hp
    have : p ∈ (T : Set ℝ²) := hp
    rw [T_eq] at this
    obtain ⟨k,rfl⟩ := this
    by_cases hk : k.val < 5
    · exact Or.inl ((mem_B k).mpr hk)
    right
    let w := witnesses k
    obtain ⟨ha,hb,hc,hd,hab,hcd,hi,hj,hnot⟩ := witness_cert k (by omega)
    refine ⟨X w.1,(mem_B _).mpr ha,X w.2.1,(mem_B _).mpr hb,
      X w.2.2.1,(mem_B _).mpr hc,X w.2.2.2,(mem_B _).mpr hd,
      X_inj.ne hab,X_inj.ne hcd,?_,(support_inc _ _ hab _).mp hi,(support_inc _ _ hcd _).mp hj⟩
    intro eq
    exact hnot ((support_inc _ _ hcd _).mpr (eq ▸ left_mem_affineSpan_pair ..))
  · rw [T_eq]
    apply rich_count X X_inj support support_inc key key_ne key_four key_inj
    exact fun i j hn hc => ⟨which i j,(key_all i j hn).2 hc⟩
#print axioms affine_sharpness
end Erdos101.FiveAnchor.AffineCertificate
