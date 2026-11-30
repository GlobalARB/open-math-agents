import research.games.PenneyBoundaryLaw
open Finset
open Penney.BoundaryFibers Penney.BoundaryLaw
namespace Penney.BoundaryMatch
noncomputable section

/-- Any of the four right endpoints equals a possible left endpoint at this cut. -/
def directed {k : ℕ} (e : Edges k) : Prop :=
  e.1.2=e.1.1 ∨ e.1.2=e.2.1 ∨ e.2.2=e.1.1 ∨ e.2.2=e.2.1

open Classical in
def matchingEdges (k : ℕ) : Finset (Edges k) := univ.filter directed

private theorem card_equal {α : Type*} [Fintype α] [DecidableEq α]
    (u : α ≃ α) : ((univ : Finset (α × α)).filter (fun z => z.1=u z.2)).card =
      Fintype.card α := by
  classical
  apply Finset.card_bij (fun z _ => z.2)
  · simp
  · intro a ha b hb he
    apply Prod.ext _ he
    exact (mem_filter.mp ha).2.trans ((congrArg u he).trans (mem_filter.mp hb).2.symm)
  · intro b _
    exact ⟨(u b,b), by simp, rfl⟩

private def permutations {k : ℕ} (a b : Bool) : Edges k ≃ Edges k :=
  let rotate : Edges k ≃ Edges k :=
    { toFun := fun ⟨⟨l,r⟩,L,R⟩ => ((L,r),(l,R))
      invFun := fun ⟨⟨l,r⟩,L,R⟩ => ((L,r),(l,R))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (if a then Equiv.prodComm _ _ else Equiv.refl _).trans
    (if b then rotate else Equiv.refl _)

def chosen {k} (a b : Bool) (e : Edges k) : Prop :=
   let x := permutations a b e
   x.1.2=x.1.1

open Classical in
theorem matches_card (k : ℕ) : (matchingEdges k).card ≤ 4*2^(3*k) := by
  classical
  let one (q : Bool × Bool) := (univ : Finset (Edges k)).filter (chosen q.1 q.2)
  let base := ((univ : Finset (W k × W k)).filter (fun z => z.1=z.2)) ×ˢ
    (univ : Finset (W k × W k))
  have hbase : base.card=2^(3*k) := by
    have hc := card_equal (α:=W k) (Equiv.refl _)
    simp only [Equiv.refl_apply] at hc
    simp only [base,card_product,card_univ,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]
    calc
      _ = 2^k * (2^k*2^k) := by
        congr 1
        exact hc.trans (by simp [W])
      _ = 2^(3*k) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
  have hcard (q) : (one q).card=base.card := by
    apply Finset.card_equiv (permutations q.1 q.2)
    intro z
    simp [one,chosen,base,eq_comm]
  have hsub : matchingEdges k ⊆ univ.biUnion one := by
    intro e he
    have hh := (mem_filter.mp he).2
    obtain hh | hh | hh | hh := hh
    · exact mem_biUnion.mpr ⟨(false,false),mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · exact mem_biUnion.mpr ⟨(false,true),mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · exact mem_biUnion.mpr ⟨(true,true),mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
    · exact mem_biUnion.mpr ⟨(true,false),mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  calc
    _ ≤ (univ.biUnion one).card := card_le_card hsub
    _ ≤ ∑ q, (one q).card := card_biUnion_le
    _ = _ := by simp [hcard,hbase,Fintype.card_prod]

theorem moderate_bound {k n} (hr : 4*k≤n) (hn : 0<n) :
    boundaryRatio (matchingEdges k) n ≤ 8*(1/2:ℝ)^k := by
  have hc : ((matchingEdges k).card:ℝ) ≤ 4*(2:ℝ)^(3*k) := by exact_mod_cast matches_card k
  have hb := boundary_ratio_bound (matchingEdges k) hr hn
  calc
    _ ≤ 2*(4*(2:ℝ)^(3*k)*(1/2:ℝ)^(4*k)) := hb.trans (by gcongr)
    _ = _ := by
      rw [show 4*k=3*k+k by omega,pow_add,one_div_pow]
      field_simp
      norm_num

end
end Penney.BoundaryMatch
