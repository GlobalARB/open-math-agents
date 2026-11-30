import research.games.PenneyFixedBoundary
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

namespace Penney.Q27MarkerCount
open Finset GlobalARB.PenneyBoundaries
noncomputable section
open scoped Classical

abbrev Pool {B : ℕ} (K : ℕ) (P Q : W B) := Fixed (K+K) P P × Fixed (K+K) Q Q
def LeftHit {B K} (P Q : W B) (j : ℕ) : Finset (Pool K P Q) :=
  (univ.filter fun x : Fixed (K+K) P P => overlap j (List.ofFn x.1) (List.ofFn x.1)) ×ˢ univ
def RightHit {B K} (P Q : W B) (j : ℕ) : Finset (Pool K P Q) :=
  univ ×ˢ (univ.filter fun x : Fixed (K+K) Q Q => overlap j (List.ofFn x.1) (List.ofFn x.1))
def Forward {B K} (P Q : W B) (j : ℕ) : Finset (Pool K P Q) :=
  univ.filter fun z => overlap j (List.ofFn z.1.1) (List.ofFn z.2.1)
def Reverse {B K} (P Q : W B) (j : ℕ) : Finset (Pool K P Q) :=
  univ.filter fun z => overlap j (List.ofFn z.2.1) (List.ofFn z.1.1)
def hits {B K} (P Q : W B) (j : ℕ) : Finset (Pool K P Q) :=
  ((LeftHit P Q j ∪ RightHit P Q j) ∪ Forward P Q j) ∪ Reverse P Q j
def good {B} (K : ℕ) (P Q : W B) : Finset (Pool K P Q) :=
  ((Ico (2*B) (K+1)).biUnion (hits P Q))ᶜ

theorem good_iff {B K} {P Q : W B} (z : Pool K P Q) : z∈good K P Q ↔
    ∀ j, 2*B≤j → j≤K → ¬overlap j (List.ofFn z.1.1) (List.ofFn z.1.1) ∧
      ¬overlap j (List.ofFn z.2.1) (List.ofFn z.2.1) ∧
      ¬overlap j (List.ofFn z.1.1) (List.ofFn z.2.1) ∧
      ¬overlap j (List.ofFn z.2.1) (List.ofFn z.1.1) := by
  simp [good,hits,LeftHit,RightHit,Forward,Reverse,not_or,and_assoc]

private theorem one_rate {a b j : ℕ} (h : a*2^j=b) : (a:ℝ)=b*(1/2:ℝ)^j := by
  have h' : (a:ℝ)*2^j=b := by exact_mod_cast h
  rw [one_div_pow]
  field_simp
  exact h'

theorem hit_bound {B K j : ℕ} (P Q : W B) (hl : 2*B≤j) (hk : j≤K) :
    ((hits (K:=K) P Q j).card:ℝ) ≤ 4*(Fintype.card (Pool K P Q):ℝ)*(1/2:ℝ)^j := by
  have h1 := fixed_self_count hl (n:=K+K) (by omega) P P
  have h2 := fixed_self_count hl (n:=K+K) (by omega) Q Q
  have h3 := fixed_cross_count hl (n:=K+K) (by omega) P P Q Q
  have h4 := fixed_cross_count hl (n:=K+K) (by omega) Q Q P P
  rw [Fintype.card_subtype] at h1 h2 h3 h4
  have hr : (Reverse (K:=K) P Q j).card=(Forward (K:=K) Q P j).card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    intro z
    simp [Reverse,Forward]
  let T := (Fintype.card (Pool K P Q):ℝ)*(1/2:ℝ)^j
  have e1 : ((LeftHit (K:=K) P Q j).card:ℝ)=T := by
    simp only [LeftHit,card_product,Finset.card_univ,Nat.cast_mul]
    rw [one_rate h1]
    simp only [T,Pool,Fintype.card_prod,Nat.cast_mul]
    ring
  have e2 : ((RightHit (K:=K) P Q j).card:ℝ)=T := by
    simp only [RightHit,card_product,Finset.card_univ,Nat.cast_mul]
    rw [one_rate h2]
    simp [T,Pool,Fintype.card_prod,mul_assoc]
  have e3 : ((Forward (K:=K) P Q j).card:ℝ)=T := one_rate h3
  have e4 : ((Reverse (K:=K) P Q j).card:ℝ)=T := by
    have hh : ((Forward (K:=K) Q P j).card:ℝ) = (Fintype.card (Pool K Q P):ℝ)*(1/2:ℝ)^j := one_rate h4
    rw [hr,hh]
    simp [T,Pool,Fintype.card_prod,mul_comm]
  let a := LeftHit (K:=K) P Q j
  let b := RightHit (K:=K) P Q j
  let c := Forward (K:=K) P Q j
  let d := Reverse (K:=K) P Q j
  have hu : (((a∪b)∪c)∪d).card ≤ a.card+b.card+c.card+d.card := by
    have hx := Finset.card_union_le a b
    have hy := Finset.card_union_le (a∪b) c
    have hz := Finset.card_union_le ((a∪b)∪c) d
    omega
  have hh : ((hits (K:=K) P Q j).card:ℝ) ≤ a.card+b.card+c.card+d.card := by exact_mod_cast hu
  change (a.card:ℝ)=T at e1
  change (b.card:ℝ)=T at e2
  change (c.card:ℝ)=T at e3
  change (d.card:ℝ)=T at e4
  rw [e1,e2,e3,e4] at hh
  dsimp [T] at hh
  linarith

theorem good_lower (K : ℕ) (P Q : W 6) :
    (Fintype.card (Pool K P Q):ℝ)*(1-4/2048) ≤ (good K P Q).card := by
  let N : ℝ := Fintype.card (Pool K P Q)
  let U := (Ico 12 (K+1)).biUnion (hits (K:=K) P Q)
  have hu : (U.card:ℝ) ≤ ∑ j ∈ Ico 12 (K+1), ((hits (K:=K) P Q j).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=Ico 12 (K+1)) (t:=hits (K:=K) P Q))
  have hb : (U.card:ℝ) ≤ 4*N*(∑ j ∈ Ico 12 (K+1), (1/2:ℝ)^j) := by
    rw [Finset.mul_sum]
    apply hu.trans (Finset.sum_le_sum _)
    intro j hj
    exact hit_bound P Q (mem_Ico.mp hj).1 (by have := (mem_Ico.mp hj).2; omega)
  have hgeo : (∑ j ∈ Ico 12 (K+1), (1/2:ℝ)^j) ≤ 1/2048 := by
    have h := geom_sum_Ico_le_of_lt_one (m:=12) (n:=K+1) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)
    norm_num at h ⊢
    exact h
  have hn : 0≤4*N := by dsimp [N]; positivity
  have hU := hb.trans (mul_le_mul_of_nonneg_left hgeo hn)
  have hcard := Finset.card_compl_add_card U
  change (good K P Q).card + U.card=Fintype.card (Pool K P Q) at hcard
  have hr : ((good K P Q).card:ℝ)+U.card=N := by dsimp [N]; exact_mod_cast hcard
  change N*(1-4/2048)≤_
  linarith

theorem fixed_card {n B} (P S : W B) (h : 4*B≤n) :
    Fintype.card (Fixed n P S) = 2^(n-2*B) := by
  obtain ⟨t,rfl⟩ : ∃t,n=(B+(0+B))+(t+(B+(0+B))) := ⟨n-4*B,by omega⟩
  rw [← Fintype.card_congr (completionEquiv (h:=0) (t:=t) P S)]
  rw [show (B+(0+B))+(t+(B+(0+B)))-2*B=t+(B+B) by omega]
  simp [Completion,Face,W,Fintype.card_prod,pow_add]
  ring

/-- Fair endpoint mass for four length-K edges. There are exactly 2^(4K)
quadruples, equivalently two independent length-2K words. -/
theorem marker_density (K : ℕ) (hK : 12≤K) (P Q : W 6) :
    (1/2:ℝ)^24*(1-4/2048) ≤ ((good K P Q).card:ℝ)*(1/2:ℝ)^(4*K) := by
  have e := good_lower K P Q
  have hn : 4*6≤K+K := by omega
  have hc : Fintype.card (Pool K P Q) * 2^24 = 2^(4*K) := by
    simp only [Pool,Fintype.card_prod,fixed_card P P hn,fixed_card Q Q hn,← pow_add]
    congr 1
    omega
  have hreal : (Fintype.card (Pool K P Q):ℝ)*2^24=2^(4*K) := by exact_mod_cast hc
  have hc' : (Fintype.card (Pool K P Q):ℝ)*(1/2:ℝ)^(4*K)=(1/2:ℝ)^24 := by
    rw [one_div_pow,one_div_pow]
    field_simp
    exact hreal
  rw [← hc']
  have hh := mul_le_mul_of_nonneg_right e (by positivity : 0≤(1/2:ℝ)^(4*K))
  linarith

#print axioms marker_density
end
end Penney.Q27MarkerCount
