import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! Boundary fibers in balanced pairs of binary words. -/
open Finset
namespace Penney.BoundaryFibers
abbrev W (n : ℕ) := Fin n → Bool
abbrev Edges (k : ℕ) := (W k × W k) × (W k × W k)

def ones {m} (w : W m) := (List.ofFn w).count true

def bits (m : ℕ) : W m ≃ Finset (Fin m) where
  toFun w := univ.filter (fun i => w i = true)
  invFun v := fun i => decide (i ∈ v)
  left_inv w := by funext i; simp
  right_inv v := by ext i; simp

private theorem bits_card {m} (w : W m) : (bits m w).card = ones w := by
  induction m with
  | zero => simp [bits,ones]
  | succ m ih =>
    rw [ones,List.ofFn_succ,List.count_cons]
    have hi := ih (fun i : Fin m => w i.succ)
    change ((univ : Finset (Fin (m+1))).filter (fun i => w i=true)).card = _
    have hsum (a : ℕ) (f : W a) : ((univ : Finset (Fin a)).filter (fun i => f i=true)).card =
        ∑ i, (if f i = true then 1 else 0 : ℕ) := by
      simpa only [Nat.cast_id] using
        (Finset.natCast_card_filter (R:=ℕ) (fun i => f i=true) univ)
    rw [hsum,Fin.sum_univ_succ,← hsum]
    change _ + ((bits m) (fun i : Fin m => w i.succ)).card = _
    rw [hi]
    cases w 0 <;> simp [ones,Nat.add_comm]

private def paired (t : ℕ) : (W t × W t) ≃ Finset (Fin t ⊕ Fin t) where
  toFun z := ((bits t) z.1).disjSum ((bits t) z.2)ᶜ
  invFun e := ((bits t).symm e.toLeft,(bits t).symm e.toRightᶜ)
  left_inv := by intro z; simp
  right_inv := by intro e; simp [Finset.toLeft_disjSum_toRight]

theorem innerFiber (t j : ℕ) : ((univ : Finset (W t × W t)).filter
    (fun z => ones z.1+(t-ones z.2)=j)).card = (2*t).choose j := by
  classical
  calc
    _ = (univ.filter (fun s : Finset (Fin t ⊕ Fin t) => s.card=j)).card := by
      apply Finset.card_equiv (paired t)
      intro z
      simp [paired,Finset.card_compl,bits_card]
    _ = _ := by simp [two_mul]

def encode (k t : ℕ) : (W k × W k) × W t ≃ W (k+(t+k)) :=
  let order : (W k × W k) × W t ≃ W k × (W t × W k) :=
    { toFun := fun ⟨⟨l,r⟩,x⟩ => (l,x,r)
      invFun := fun ⟨l,x,r⟩ => ((l,r),x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  order.trans ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv t k)).trans (Fin.appendEquiv k _))

theorem encoding (k t : ℕ) (l r : W k) (u : W t) :
    List.ofFn (encode k t ((l,r),u)) = List.ofFn l ++ List.ofFn u ++ List.ofFn r := by
  simp [encode,Fin.appendEquiv,List.ofFn_fin_append,List.append_assoc]

def edgeOnes {k : ℕ} (e : Edges k) :=
  ones e.1.1 + ones e.1.2 + (2*k-(ones e.2.1 + ones e.2.2))

theorem ones_le {k : ℕ} (u : W k) : ones u ≤ k :=
  by simpa [ones] using List.count_le_length (l := List.ofFn u) (a := true)

theorem edgeOnes_le {k : ℕ} (e : Edges k) : edgeOnes e ≤ 4*k := by
  have := ones_le e.1.1; have := ones_le e.1.2
  have := ones_le e.2.1; have := ones_le e.2.2
  unfold edgeOnes
  omega

theorem equal_at_edges {k t : ℕ} (e : Edges k) (h : 2*k≤t) :
    ((univ : Finset (W t × W t)).filter (fun z =>
      ones (encode k t (e.1,z.1)) = ones (encode k t (e.2,z.2)))).card =
        (2*t).choose (k+(t+k)-edgeOnes e) := by
  rcases e with ⟨⟨l,r⟩,⟨l',r'⟩⟩
  rw [← innerFiber]
  congr 1
  apply filter_congr
  intro z _
  have h₁ := ones_le l
  have h₂ := ones_le r
  have h₃ := ones_le l'
  have h₄ := ones_le r'
  have hi := ones_le z.2
  simp only [ones,encoding,List.count_append,edgeOnes] at *
  omega
end Penney.BoundaryFibers
